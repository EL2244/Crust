//go:build !purego && !goexperiment.runtimesecret && !conditions

package fastp

import (
	"bytes"
	"encoding/binary"
	"flag"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"syscall"
	"testing"
	"unsafe"

	"fastp/internal/checkasm"
)

var cores = []struct {
	name          string
	vendor, model uint32
	lacks         string // as a setting of GODEBUG
}{
	{"Cascade Lake", genuineIntel, 0x50657, "cpu.avx512ifma=off"},
	{"Ice Lake", genuineIntel, 0x606a6, ""},
	{"Sapphire Rapids", genuineIntel, 0x806f8, ""},
	{"Emerald Rapids", genuineIntel, 0xc06f2, ""},
	{"Granite Rapids", genuineIntel, 0xa06d1, ""},
	{"Zen 2", authenticAMD, 0x830f10, "cpu.avx512f=off"},
	{"Zen 3", authenticAMD, 0xa00f11, "cpu.avx512f=off"},
	{"Zen 4", authenticAMD, 0xa10f11, ""},
	{"Zen 5", authenticAMD, 0xb00f21, ""},
}

// asCores runs tests in copies of this program in which cpuModel names another core, perhaps only one with IFMA.
func asCores(t *testing.T, ifma bool, f func(t *testing.T, core string, run func(job string, flags ...string) string)) {
	if standard || race || testing.Short() || testing.CoverMode() != "" {
		t.Skip("other code, or too slow")
	}
	needs(t, "ifma")
	self, _ := os.Executable()
	program, _ := os.ReadFile(self)
	entry := unsafe.Slice((*byte)(unsafe.Add(nil, checkasm.Entry("fastp.cpuModel"))), 20)
	if bytes.Count(program, entry) != 1 {
		t.Fatal("cpuModel is not found")
	}
	for _, core := range cores {
		if ifma && core.lacks != "" {
			continue
		}
		t.Run(core.name, func(t *testing.T) {
			t.Parallel()
			code := binary.LittleEndian.AppendUint32([]byte("\xc7\x44\x24\x08"), core.vendor) // MOVL $vendor, 8(SP)
			code = binary.LittleEndian.AppendUint32(append(code, "\xc7\x44\x24\x0c"...), core.model)
			file := filepath.Join(t.TempDir(), "copy")
			syscall.ForkLock.RLock() // a child that inherits the open file would keep it from being run
			err := os.WriteFile(file, bytes.Replace(program, entry, append(code, "\xc3\xcc\xcc\xcc"...), 1), 0o700)
			if syscall.ForkLock.RUnlock(); err != nil {
				t.Fatal(err)
			}
			f(t, core.name, func(job string, flags ...string) string {
				child := exec.Command(file, flags...)
				child.Env = append(os.Environ(), "FASTP_CHILD=1", "FASTP_WANT=", "FASTP_REQUIRE=", "GODEBUG="+core.lacks, "FASTP_PACE="+job)
				out, err := child.CombinedOutput()
				if strings.Contains(string(out), "ptrace is not allowed") {
					lacks(t, "ptrace", err)
				} else if err != nil {
					t.Fatalf("%v\n%s", err, out)
				}
				return string(out)
			})
		})
	}
}

var allCores = flag.Bool("allcores", false, "TestOtherCores runs TestTraces too")

// The code for other cores gives the same results, and keeps to its memory.
func TestOtherCores(t *testing.T) {
	asCores(t, false, func(_ *testing.T, _ string, run func(string, ...string) string) {
		tests := "RFC|CAVP|Wycheproof.*|AgainstCrypto.*|EdgeScalars|Undecided|SecretsCleared|Wiped|Registers|Fences|Gap|Places|Sizes"
		if *allCores {
			tests += "|Traces"
		}
		run("", "-test.run=^Test("+tests+")$", "-test.parallel=2")
	})
}

// Fences and instructions on 512 bits change no result. So they are counted in single steps, call by call, and compared with
// testdata/paces.txt.
func TestPaces(t *testing.T) {
	job := os.Getenv("FASTP_PACE")
	for _, c := range subjects() {
		if !c.shipped() {
			continue
		}
		key, private, public := c.keys()
		dh, _ := key.PublicKey.ECDH()
		kept, digest := c.newPeer(dh, c.secret), random(c.hash.Size())
		rs, _ := private.SignRaw(digest)
		for name, call := range map[string]func(){
			"key":          func() { private.makePoint() },
			"sign":         func() { _, _ = private.SignRaw(digest) },
			"ECDH":         func() { _, _ = private.ECDH(dh) },
			"ECDH, kept":   func() { _, _ = private.ECDHWith(kept) },
			"verify":       func() { VerifyRaw(&key.PublicKey, digest, rs) },
			"verify, kept": func() { public.VerifyRaw(digest, rs) },
		} {
			if job == c.name[:5]+" "+name {
				*allSteps = true
				fences, wide := 0, 0
				for _, s := range trace(t, 1, func(int) {}, call, nil, false) {
					if code := codeAt(s[0]); string(code[:3]) == "\x0f\xae\xe8" {
						fences++
					} else if code[0] == 0x62 && code[3]>>5&3 == 2 {
						wide++
					}
				}
				fmt.Printf("%s %d, %d;\n", name, fences, wide)
			}
		}
	}
	if job != "" {
		return
	}
	want, _ := os.ReadFile("testdata/paces.txt")
	asCores(t, true, func(t *testing.T, core string, run func(string, ...string) string) {
		for _, curve := range []string{"P-384", "P-521"} {
			got := core + ", " + curve
			for _, name := range []string{"key", "sign", "ECDH", "ECDH, kept", "verify", "verify, kept"} {
				found, _, _ := strings.Cut(run(curve+" "+name, "-test.run=^TestPaces$"), ";")
				got += "; " + found
			}
			if !strings.Contains(string(want), got+"\n") {
				t.Errorf("testdata/paces.txt lacks the line\n%s\nAdd it once these calls have been timed under load on that core.", got)
			}
		}
	})
}
