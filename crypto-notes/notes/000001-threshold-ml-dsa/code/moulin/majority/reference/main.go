// A second program for majority Moulin. check.py describes it and runs it.
package main

import (
	"encoding/hex"
	"flag"
	"fmt"
	"os"
	"path/filepath"
	"strings"
)

var runsTxt map[string]string

// same32 compares a value with the line of this name in runs.txt, sealed.txt or key-file.txt.
func same32(key string, b []byte) {
	w, ok := runsTxt[key]
	if !ok {
		return
	}
	delete(runsTxt, key)
	note("value "+key, w == hex.EncodeToString(b), "")
}

var allPass, verbose = true, false

func note(what string, ok bool, more string) {
	allPass = allPass && ok
	fmt.Printf("%s %-32s %s\n", map[bool]string{true: "pass", false: "FAIL"}[ok], what, more)
}

func main() {
	base := flag.String("vectors", "../vectors", "the folder of the vector files")
	form := flag.String("form", "plain", "plain or sealed")
	world := flag.String("world", "vectors", "vectors, wide, extra, even or key file")
	only := flag.String("only", "all", "the runs after key generation")
	line := flag.String("refuse", "", "one line of refusals.txt")
	ends := flag.String("ends", "", "one line of ends.txt")
	helped := flag.Bool("helped", false, "helped Moulin, with its folder of vectors")
	flag.BoolVar(&verbose, "v", false, "show each refused task and each message")
	flag.Parse()
	if *ends != "" {
		playEnds(*ends)
		return
	}
	if *line != "" {
		*form, *world, *only = readRefusal(*line)
	}
	note("the table of the sampler", tailBig[1].String() == "164999023481687556270983098898619259518" && tailBig[155].String() == "11774187", "")
	messages, values := "messages.txt", "runs.txt"
	if *form == "sealed" {
		messages, values = "messages-sealed.txt", "sealed.txt"
	}
	if *helped {
		noPins, metered = true, true
	} else {
		loadPins(filepath.Join(*base, messages))
	}
	runsTxt = map[string]string{}
	if *world == "key file" {
		values, noPins = "key-file.txt", true
	}
	if *helped && *world == "wide" {
		values = "wide.txt"
	}
	if *world == "vectors" || noPins {
		b, err := os.ReadFile(filepath.Join(*base, values))
		if err != nil {
			panic(err)
		}
		for _, l := range strings.Split(string(b), "\n") {
			if k, v, ok := strings.Cut(l, " = "); ok {
				runsTxt[k] = v
			}
		}
	}
	w := &World{name: *world, sealed: *form == "sealed", helped: *helped}
	if w.helped {
		playHelped(w, *only)
	} else {
		play(w, *only)
	}
	for k := range runsTxt {
		note("value "+k, false, "not compared")
	}
	left, keys := 0, append([]string{}, pinOrder...)
	for k := range extra {
		keys = append(keys, k)
	}
	for _, k := range keys {
		of := "vectors"
		if a, _, _ := strings.Cut(k, " "); a == "wide" || a == "extra" || a == "even" {
			of = a
		}
		if of == *world && !met[k] {
			left++
		}
	}
	note("all lines of the world met", left == 0, fmt.Sprint(left, " left"))
	fmt.Println("WORLD", *world, *form, map[bool]string{true: "pass", false: "FAIL"}[allPass])
}
