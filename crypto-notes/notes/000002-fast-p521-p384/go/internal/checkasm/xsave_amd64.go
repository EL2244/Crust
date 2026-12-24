package checkasm

// MasksAt returns the place of K0 in the area of XSAVE, which the processor chooses. TestTraces wants it under purego too.
func MasksAt() uint32
