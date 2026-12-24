//go:build goexperiment.runtimesecret && linux && (amd64 || arm64)

package fastp

import "runtime/secret"

// erasing runs f, and then clears the stack and the registers that it used.
func erasing(f func()) { secret.Do(f) }
