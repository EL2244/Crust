package fastp

import (
	"crypto/sha256"
	"fmt"
	"io"
	"os"
	"path"
	"reflect"
	"runtime"
	"strings"
	"sync"
	"testing"
	"unsafe"
)

// spell writes all that v reaches in this package: numbers, the names of functions, and what pools and lazy values make.
func spell(w io.Writer, seen map[any]bool, v reflect.Value) {
	if !v.CanAddr() {
		p := reflect.New(v.Type()).Elem()
		p.Set(v)
		v = p
	}
	v = reflect.NewAt(v.Type(), unsafe.Pointer(v.UnsafeAddr())).Elem() // opens fields that are not exported
	switch x := v.Addr().Interface().(type) {
	case *sync.Pool:
		spell(w, seen, reflect.ValueOf(x.New()))
		return
	case *func() *comb:
		spell(w, seen, reflect.ValueOf((*x)()))
		return
	}
	switch v.Kind() {
	case reflect.Pointer, reflect.Interface:
		if _, _ = fmt.Fprintln(w, v.IsNil()); v.IsNil() || v.Kind() == reflect.Pointer && seen[v.Interface()] {
			return
		} else if v.Kind() == reflect.Pointer {
			seen[v.Interface()] = true
		}
		spell(w, seen, v.Elem())
	case reflect.Struct:
		if v.Type().PkgPath() == reflect.TypeFor[curve]().PkgPath() {
			_, _ = fmt.Fprintln(w, v.Type())
			for i := range v.NumField() {
				if name := v.Type().Field(i).Name; name != "pace" && name != "wide" && name != "slowly" { // these follow the core (TestModels, TestSlowly)
					spell(w, seen, v.Field(i))
				}
			}
		}
	case reflect.Slice, reflect.Array:
		_, _ = fmt.Fprintln(w, v.Type(), v.Len())
		for i := range v.Len() {
			spell(w, seen, v.Index(i))
		}
	case reflect.Func:
		_, _ = fmt.Fprintln(w, path.Base(runtime.FuncForPC(v.Pointer()).Name()))
	default:
		_, _ = fmt.Fprintln(w, v)
	}
}

// spelt is for comparisons: reflect.DeepEqual calls functions different.
func spelt(v any) string {
	var b strings.Builder
	spell(&b, map[any]bool{}, reflect.ValueOf(v))
	return b.String()
}

// What the package computes when it starts is what the proofs read as literals, also after work on secrets.
func TestConstants(t *testing.T) {
	want, err := os.ReadFile("testdata/constants.txt")
	if err != nil {
		t.Fatal(err)
	}
	each(t, func(t *testing.T, c subject) {
		calls, _ := c.busy()
		for _, call := range calls {
			call()
		}
		h := sha256.New()
		spell(h, map[any]bool{}, reflect.ValueOf([]any{c.curve, c.Params().Name, fmt.Sprint(c.ecdh), newHash(c.hash).Sum(nil),
			zero, one, head, format384, format521}))
		if got := fmt.Sprintf("%s %x", c.name, h.Sum(nil)); !strings.Contains(string(want), got) {
			t.Errorf("testdata/constants.txt lacks the line\n%s\nAdd it once check.sh of the proofs has passed on this code and this version of Go.", got)
		}
	})
}
