//go:build goexperiment.runtimesecret && linux && (amd64 || arm64)

package fastp

import (
	"runtime/secret"
	"testing"
)

// Both functions of secretly run under secret.Do, which does the clearing in this build.
func TestErasing(t *testing.T) {
	var first, second bool
	secretly(func() { first = secret.Enabled() }, func() { second = secret.Enabled() })
	if !first || !second || secret.Enabled() {
		t.Error(first, second, secret.Enabled())
	}
}
