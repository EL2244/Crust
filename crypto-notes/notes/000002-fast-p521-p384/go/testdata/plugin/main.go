// This plugin checks signatures when it is opened (see modes.sh).
package main

import (
	"crypto/ecdsa"
	"crypto/elliptic"
	"crypto/rand"
	"os"

	"fastp"
)

func init() {
	for _, c := range []elliptic.Curve{elliptic.P384(), elliptic.P521()} {
		key, _ := fastp.GenerateKey(c)
		signature, _ := key.Sign(rand.Reader, []byte{1}, nil)
		if !ecdsa.VerifyASN1(key.PublicKey(), []byte{1}, signature) || !fastp.VerifyASN1(key.PublicKey(), []byte{1}, signature) {
			os.Exit(1)
		}
	}
}

func main() {}
