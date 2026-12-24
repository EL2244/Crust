//go:build !(linux && (amd64 || arm64))

package fastp

func wipeSignalStack() {}
