//go:build linux

package fastp

import (
	"bytes"
	"os"
	"reflect"
	"runtime"
	"syscall"
	"testing"
	"unsafe"
)

// fenced returns size bytes that touch, in front or behind, a page whose use ends the program.
func fenced(t *testing.T, size int, front bool) unsafe.Pointer {
	page := os.Getpagesize()
	all, err := syscall.Mmap(-1, 0, (size/page+3)*page, syscall.PROT_NONE, syscall.MAP_PRIVATE|syscall.MAP_ANON)
	if err != nil || syscall.Mprotect(all[page:len(all)-page], syscall.PROT_READ|syscall.PROT_WRITE) != nil {
		t.Fatal("no memory: ", err)
	}
	t.Cleanup(func() { _ = syscall.Munmap(all) })
	if front {
		return unsafe.Pointer(&all[page])
	}
	return unsafe.Add(unsafe.Pointer(&all[len(all)-page-1]), 1-size)
}

const guard = 0xa5a5a5a5a5a5a5a5

// No operation reads or writes outside its workspace and tables, or writes to planes behind their capacity.
func TestFences(t *testing.T) {
	each(t, func(t *testing.T, c subject) {
		configs := map[int][]config{384: configs384, 521: configs521}[c.bits]
		for _, front := range []bool{true, false} {
			type fence struct {
				planes   [][stride]uint64
				capacity int
			}
			var all []fence
			var moved []config
			var kept []field // and so what they point to
			defer func() { runtime.KeepAlive(kept) }()
			for _, use := range configs {
				moved = append(moved, config{name: use.name, units: use.units, newField: func(n int) field {
					f := use.newField(n)
					if p := reflect.ValueOf(f); use.name == "ifma" || use.name == "avx2" { // a struct that begins with a space; use.newField keeps its format alive
						size := int(p.Type().Elem().Size())
						q := fenced(t, size, front)
						copy(unsafe.Slice((*byte)(q), size), unsafe.Slice((*byte)(p.UnsafePointer()), size))
						planes := (*space)(q)[:]
						if use.name == "avx2" {
							planes = planes[:10] // the next is scratch
						}
						for k := range planes {
							for i := n; i < stride; i++ {
								planes[k][i] = guard
							}
						}
						all = append(all, fence{planes, n})
						return reflect.NewAt(p.Type().Elem(), q).Interface().(field)
					}
					if use.name == "words" { // a slice of elements, alone in a struct
						*(*unsafe.Pointer)(reflect.ValueOf(f).UnsafePointer()) = fenced(t, n*8*c.p.size, front)
						return f
					}
					if v := reflect.ValueOf(f); v.Kind() == reflect.Pointer { // another struct, which clears what lies behind its capacity
						q := reflect.NewAt(v.Type().Elem(), fenced(t, int(v.Type().Elem().Size()), front))
						q.Elem().Set(v.Elem())
						kept = append(kept, f)
						return q.Interface().(field)
					}
					v := reflect.New(reflect.TypeOf(f)) // a slice of elements
					v.Elem().Set(reflect.ValueOf(f))
					*(*unsafe.Pointer)(v.UnsafePointer()) = fenced(t, n*8*c.p.size, front)
					return v.Elem().Interface().(field)
				}})
				if c.name[6:] == use.name {
					break
				}
			}
			c.curve = newCurve(c.Curve, c.ecdh, c.hash, moved)
			for _, s := range []*shape{c.publicOnce, c.secretOnce} { // their tables lie in the workspace
				fresh := s.work.New
				s.work.New = func() any {
					w := fresh().(*work)
					n := len(w.once.tables[0])
					w.once.tables[0] = unsafe.Slice((*uint64)(fenced(t, 8*n, front)), n)
					return w
				}
			}
			key, private, public := c.keys()
			once, _ := c.newPublicKey(&key.PublicKey, c.publicOnce)
			dh, _ := key.ECDH()
			peers := []*Peer{c.newPeer(dh.PublicKey(), c.secret), c.newPeer(dh.PublicKey(), c.secretOnce)}
			for _, cb := range []*comb{c.secret.base(), c.public.base(), public.comb, peers[0].comb} {
				for i, table := range cb.tables {
					cb.tables[i] = unsafe.Slice((*uint64)(fenced(t, 8*len(table), front)), len(table))
					copy(cb.tables[i], table)
				}
			}
			want, _ := dh.ECDH(dh.PublicKey())
			for range 20 {
				digest := random(c.hash.Size())
				rs, _ := private.SignRaw(digest)
				x, _ := private.ECDHWith(peers[0])
				y, _ := private.ECDHWith(peers[1])
				z, _ := private.ECDH(dh.PublicKey())
				if !public.VerifyRaw(digest, rs) || !once.VerifyRaw(digest, rs) || !bytes.Equal(x, want) || !bytes.Equal(y, want) ||
					!bytes.Equal(z, want) || !bytes.Equal(private.makePoint(), dh.PublicKey().Bytes()) {
					t.Fatal("wrong results")
				}
			}
			for _, p := range all {
				for k := range p.planes {
					for _, word := range p.planes[k][p.capacity:] {
						if word != guard {
							t.Fatal("a write behind the capacity in plane ", k)
						}
					}
				}
			}
		}
	})
}
