package fastp_test

import (
	"bytes"
	"crypto/ecdh"
	"crypto/elliptic"
	"crypto/rand"
	"crypto/sha512"
	"fmt"
	"log"

	"fastp"
)

func Example() {
	check := func(err error) {
		if err != nil {
			log.Fatal(err)
		}
	}
	private, err := fastp.GenerateKey(elliptic.P521())
	check(err)
	digest := sha512.Sum512([]byte("hello"))
	signature, err := private.SignRaw(digest[:])
	check(err)

	public, err := fastp.NewPublicKey(private.PublicKey()) // keep it: its tables pay over many signatures
	check(err)
	fmt.Println(public.VerifyRaw(digest[:], signature))

	peer, err := ecdh.P521().GenerateKey(rand.Reader)
	check(err)
	secret, err := private.ECDH(peer.PublicKey())
	check(err)
	ours, err := private.PublicKey().ECDH()
	check(err)
	theirs, err := peer.ECDH(ours) // on the peer's side
	check(err)
	fmt.Println(bytes.Equal(secret, theirs))

	// Keys that are seen once can stay bytes.
	fmt.Println(fastp.VerifyBytes(elliptic.P521(), private.PublicKeyBytes(), digest[:], signature))
	again, err := private.ECDHBytes(peer.PublicKey().Bytes())
	check(err)
	fmt.Println(bytes.Equal(secret, again))
	// Output:
	// true
	// true
	// true
	// true
}
