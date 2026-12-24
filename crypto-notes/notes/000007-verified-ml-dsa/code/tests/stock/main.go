// Go's ML-DSA behind the lines of ossl.c (keygen, pure, det, signmu, vpure). Built as a package inside the standard library, by an overlay.
package main

import (
	"bufio"
	"crypto/internal/fips140/mldsa"
	"encoding/hex"
	"fmt"
	"os"
	"strings"
)

func main() {
	newPub, newPriv := mldsa.NewPublicKey87, mldsa.NewPrivateKey87
	switch os.Getenv("SET") {
	case "44":
		newPub, newPriv = mldsa.NewPublicKey44, mldsa.NewPrivateKey44
	case "65":
		newPub, newPriv = mldsa.NewPublicKey65, mldsa.NewPrivateKey65
	}
	r := bufio.NewReaderSize(os.Stdin, 1<<22)
	for {
		l, err := r.ReadString('\n')
		if err != nil {
			return
		}
		f := strings.Fields(l)
		a := make([][]byte, len(f))
		for i := 1; i < len(f); i++ {
			if f[i] != "-" {
				a[i-1], _ = hex.DecodeString(f[i])
			}
		}
		if f[0] == "vpure" {
			p, err := newPub(a[0])
			if err == nil && mldsa.Verify(p, a[2], a[3], string(a[1])) == nil {
				fmt.Println(1)
			} else {
				fmt.Println(0)
			}
			continue
		}
		k, _ := newPriv(a[0])
		var s []byte
		switch f[0] {
		case "keygen":
			fmt.Printf("%x %x\n", k.PublicKey().Bytes(), mldsa.TestingOnlyPrivateKeySemiExpandedBytes(k))
			continue
		case "pure":
			s, err = mldsa.TestingOnlySignWithRandom(k, a[2], string(a[1]), a[3])
		case "det":
			s, err = mldsa.SignDeterministic(k, a[2], string(a[1]))
		case "signmu":
			s, err = mldsa.TestingOnlySignExternalMuWithRandom(k, a[1], a[2])
		}
		if err != nil {
			fmt.Println("-")
		} else {
			fmt.Printf("%x\n", s)
		}
	}
}
