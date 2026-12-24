package fastp

import (
	"crypto/rand"
	"reflect"
	"strings"
)

// systemReader says whether rand.Reader is the standard library's own, by the package of its type
// (TestDrawnOnOneThread).
func systemReader() bool { return strings.HasPrefix(reflect.TypeOf(rand.Reader).PkgPath(), system) }

var system = "crypto/internal/"
