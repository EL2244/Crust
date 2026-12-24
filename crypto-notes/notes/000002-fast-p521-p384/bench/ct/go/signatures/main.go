//go:build ct

// signatures CURVE TABLE > OUT: the signatures r ‖ s that the operation sign makes from the records of a table of
// follow.py, as a table of the same form, for stale.py.
package main

import (
	"encoding/binary"
	"os"

	"fastp"
)

func main() {
	table, err := os.ReadFile(os.Args[2])
	if err != nil {
		panic(err)
	}
	n, size := int(binary.LittleEndian.Uint32(table)), int(binary.LittleEndian.Uint32(table[4:]))
	length := size / 3 * 2 // a record holds three inputs of the curve's size
	for _, op := range fastp.CTOps("go") {
		if op.Curve == os.Args[1] && op.Name == "sign" {
			os.Stdout.Write(binary.LittleEndian.AppendUint32(table[:4:4], uint32(length)))
			for i := range n {
				work, out := make([]byte, op.WorkLen), make([]byte, 1+length)
				op.Prepare(work, table[8+i*(size+1)+1:][:size])
				if op.Run(out[1:], work) != 0 {
					panic("refused")
				}
				os.Stdout.Write(out)
			}
		}
	}
}
