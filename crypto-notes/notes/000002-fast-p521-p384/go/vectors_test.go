package fastp

import (
	"bytes"
	"compress/gzip"
	"crypto"
	"crypto/ecdsa"
	_ "crypto/sha1"
	_ "crypto/sha256"
	"crypto/sha3"
	"encoding/hex"
	"encoding/json"
	"fmt"
	"io"
	"math/big"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

type hexBytes []byte

func (h *hexBytes) UnmarshalText(text []byte) (err error) {
	*h, err = hex.AppendDecode(nil, text)
	return err
}

type wycheproofGroup struct {
	PublicKey struct{ Uncompressed hexBytes }
	Sha       string
	Tests     []struct {
		TcID                              int
		Msg, Sig, Public, Private, Shared hexBytes
		Result                            string
	}
}

func unpacked(t *testing.T, name string) []byte {
	f, err := os.Open(name)
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = f.Close() }()
	z, err := gzip.NewReader(f)
	if err != nil {
		t.Fatal(err)
	}
	data, err := io.ReadAll(z)
	if err != nil {
		t.Fatal(err)
	}
	return data
}

func wycheproof(t *testing.T, name string) []wycheproofGroup {
	var file struct {
		NumberOfTests int
		TestGroups    []wycheproofGroup
	}
	err, count := json.Unmarshal(unpacked(t, name), &file), 0
	for _, g := range file.TestGroups {
		count += len(g.Tests)
	}
	if err != nil || count == 0 || count != file.NumberOfTests {
		t.Fatal("cannot read ", name)
	}
	return file.TestGroups
}

func hashed(name string, message []byte) []byte {
	for h := crypto.SHA1; h <= crypto.SHA3_512; h++ {
		if h.String() == name {
			f := h.New()
			f.Write(message)
			return f.Sum(nil)
		}
	}
	return sha3.SumSHAKE256(message, 64)
}

func TestWycheproofECDSA(t *testing.T) {
	each(t, func(t *testing.T, c subject) {
		files, _ := filepath.Glob(fmt.Sprintf("testdata/ecdsa_secp%dr1_*", c.bits))
		if len(files) != map[int]int{384: 9, 521: 5}[c.bits] {
			t.Error("files: ", files)
		}
		for _, name := range files {
			if testing.Short() && !strings.Contains(name, fmt.Sprint("sha", 8*c.hash.Size())) {
				continue
			}
			method, function := (*PublicKey).VerifyASN1, VerifyASN1
			if strings.Contains(name, "p1363") {
				method, function = (*PublicKey).VerifyRaw, VerifyRaw
			}
			for _, g := range wycheproof(t, name) {
				key, err := ecdsa.ParseUncompressedPublicKey(c.Curve, g.PublicKey.Uncompressed)
				if err != nil {
					t.Fatal(err)
				}
				kept, _ := c.newPublicKey(key, c.public)
				once, _ := c.newPublicKey(key, c.publicOnce)
				fallback := c.shipped() && strings.Contains(name, "p1363")
				for _, v := range g.Tests {
					digest, want := hashed(g.Sha, v.Msg), v.Result == "valid"
					if method(kept, digest, v.Sig) != want || method(once, digest, v.Sig) != want ||
						fallback && (len(v.Sig) == 2*c.size && len(digest) > 0 && kept.standardVerify(digest, v.Sig)) != want ||
						c.shipped() && function(key, digest, v.Sig) != want {
						t.Errorf("%s, case %d", name, v.TcID)
					}
				}
			}
		}
	})
}

func TestWycheproofECDH(t *testing.T) {
	each(t, func(t *testing.T, c subject) {
		count := 0
		for _, v := range wycheproof(t, fmt.Sprintf("testdata/ecdh_secp%dr1_ecpoint_test.json.gz", c.bits))[0].Tests {
			peer, err := c.ecdh.NewPublicKey(v.Public) // refuses invalid and compressed points
			d := append(make([]byte, c.size), v.Private...)
			private, _ := c.parsePrivateKey(d[len(d)-c.size:])
			if _, err2 := private.ECDHBytes(v.Public); (err == nil) != (err2 == nil) {
				t.Errorf("case %d: %v, %v", v.TcID, err, err2)
			}
			if err != nil && v.Result != "valid" {
				continue
			}
			once, _ := private.ECDH(peer)
			kept := once
			if !testing.Short() || count%16 == 0 {
				kept, _ = private.ECDHWith(c.newPeer(peer, c.secret))
			}
			if count++; !bytes.Equal(once, v.Shared) || !bytes.Equal(kept, v.Shared) || v.Result == "invalid" {
				t.Errorf("case %d", v.TcID)
			}
		}
		if count != map[int]int{384: 771, 521: 632}[c.bits] {
			t.Error("cases: ", count)
		}
	})
}

// lines runs the lines "sign curve d k digest rs", "verify curve Q digest rs ok", "base curve d Q", "check curve Q ok"
// and "ecdh curve d peer secret", where the last word can be "reject". If the nonces are those of RFC 6979, Sign finds
// them.
func lines(t *testing.T, data []byte, rfc6979 bool, want map[int]int) {
	each(t, func(t *testing.T, c subject) {
		count := 0
		for line := range strings.Lines(string(data)) {
			part := strings.Fields(line)
			if part[1] != fmt.Sprint("p", c.bits) {
				continue
			}
			var x [4][]byte
			for i, w := range part[2:] {
				x[i], _ = hex.DecodeString(w)
			}
			good, agrees := part[len(part)-1] != "reject", false
			private, _ := c.parsePrivateKey(x[0])
			switch part[0] {
			case "sign":
				e := c.digest(x[2])
				rs, _ := private.signWith(c.secret.work.New().(*work), c.secret.base(), new(words).setBytes(x[1]), &e, make([]byte, 2*c.size))
				if agrees = bytes.Equal(rs, x[3]); rfc6979 {
					h := map[int]crypto.Hash{20: crypto.SHA1, 28: crypto.SHA224, 32: crypto.SHA256, 48: crypto.SHA384, 64: crypto.SHA512}[len(x[2])]
					der, _ := private.Sign(nil, x[2], h)
					agrees = agrees && bytes.Equal(raw(c.size, der), x[3])
				}
			case "verify", "check":
				key := &ecdsa.PublicKey{Curve: c.Curve, X: new(big.Int).SetBytes(x[0][:c.size]), Y: new(big.Int).SetBytes(x[0][c.size:])}
				kept, err := c.newPublicKey(key, c.public)
				once, _ := c.newPublicKey(key, c.publicOnce)
				_, err2 := c.fixedKey().ECDHBytes(append([]byte{4}, x[0]...))
				if agrees = (err == nil) == good && (err2 == nil) == good; part[0] == "verify" {
					agrees = (err == nil && kept.VerifyRaw(x[1], x[2])) == good && (err == nil && once.VerifyRaw(x[1], x[2])) == good
				}
			case "base":
				agrees = bytes.Equal(private.makePoint()[1:], x[1])
			case "ecdh":
				peer, err := c.ecdh.NewPublicKey(x[1])
				_, err2 := private.ECDHBytes(x[1])
				if agrees = !good && err2 != nil; err == nil {
					once, _ := private.ECDH(peer)
					kept, _ := private.ECDHWith(c.newPeer(peer, c.secret))
					agrees = good && bytes.Equal(once, x[2]) && bytes.Equal(kept, x[2])
				}
			}
			if count++; !agrees {
				t.Error(line)
			}
		}
		if count != want[c.bits] {
			t.Error("lines: ", count)
		}
	})
}

func TestRFC(t *testing.T) {
	data, err := os.ReadFile("testdata/rfc.txt")
	if err != nil {
		t.Fatal(err)
	}
	lines(t, data, true, map[int]int{384: 12, 521: 12})
}

func TestCAVP(t *testing.T) {
	if testing.Short() {
		t.Skip("short")
	}
	lines(t, unpacked(t, "testdata/nist.txt.gz"), false, map[int]int{384: 256, 521: 260})
}

func (c subject) fixedKey() *PrivateKey {
	k, _ := c.parsePrivateKey(c.bytes(big.NewInt(5)))
	return k
}
