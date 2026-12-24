// ctgo is bench/ct's sample.c, for Go without cgo.
//
//	ctgo LIB                                lists the operations (LIB: go, avx2, ifma, words, neon, sve2, control, early)
//	ctgo LIB CURVE OP TABLE OUT [options]   times them as sample.c does (sample.go)
//	ctgo -step LIB [CURVE OP TABLE]         lists these and more, or runs record CT_RECORD once between two marks for the taint tools (step.go)
//	ctgo -aim LIB CURVE OP TABLE CALLS STRIDE [-h]   the pointer probe of aim.c (aim_amd64.go)
package main

import (
	"fmt"
	"os"
	"runtime"
	"strings"

	"fastp"
)

const outMax = 1024

func init() { runtime.LockOSThread() }

func die(a ...any) { fmt.Fprintln(os.Stderr, append([]any{"ctgo:"}, a...)...); os.Exit(2) }

func main() {
	var args, options []string
	step := len(os.Args) > 1 && os.Args[1] == "-step"
	for i := 1; i < len(os.Args); i++ {
		if a := os.Args[i]; a[0] != '-' {
			args = append(args, a)
		} else if options = append(options, a); len(a) == 2 && strings.Contains("snrcmwxqezk", a[1:]) {
			i++
			options = append(options, os.Args[i])
		}
	}
	if len(args) == 0 {
		fmt.Println(fastp.CTLibs())
		return
	}
	ops, name := controls(), args[0]
	if name == "early" {
		ops = []fastp.CTOp{early}
	} else if name != "control" {
		ops, name = fastp.CTOps(name), "go-"+name
	}
	for i := range ops {
		o := &ops[i]
		if len(args) == 1 {
			if !step && strings.HasPrefix(o.Name, "api_") || step && (strings.HasSuffix(o.Name, "_key") || o.Name == "sign_nil") {
				continue
			}
			fmt.Println(name, o.Curve, o.Name, o.Inputs)
		} else if len(args) > 2 && o.Curve == args[1] && o.Name == args[2] {
			if step {
				stepOne(o, args[3])
				return
			}
			if os.Args[1] == "-aim" {
				aim(o, append(args[3:], options...))
				return
			}
			sample(name, o, append(args[3:], options...))
			return
		}
	}
	if len(args) > 1 {
		die("no such operation")
	}
}
