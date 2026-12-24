package main

import (
	"os"
	"path/filepath"
	"regexp"
	"strings"
	"testing"
)

// played runs instructions on small numbers, with zero and one in their places, and follows the weights.
func played(t *testing.T, list [][5]any, room map[int]int, weight map[int]int) {
	const p = 1<<31 - 1
	room[zeroAt], room[oneAt], weight[zeroAt], weight[oneAt] = 0, 1, 1, 1
	for _, x := range list {
		for i := range x[1].(int) {
			d, a, b := x[2].(int)+i, x[3].(int)+i, x[4].(int)+i
			if x[0] == "FILL" {
				b = a
			}
			if weight[a] == 0 || weight[b] == 0 {
				t.Fatal("read before it is written: ", x)
			}
			room[d] = map[any]int{"MUL": room[a] * room[b] % p, "SQR": room[a] * room[a] % p, "ADD": (room[a] + room[b]) % p,
				"SUB": (room[a] - room[b] + p) % p, "FILL": room[a]}[x[0]]
			if weight[d] = map[any]int{"MUL": 1, "SQR": 1, "SUB": 1, "ADD": weight[a] + weight[b], "FILL": weight[a]}[x[0]]; weight[d] > 7 {
				t.Fatal("too heavy: ", x)
			}
		}
	}
}

func TestCompile(t *testing.T) {
	lines := []string{"c = (a + 2 b)^2 - 3 a b", "d = -(a c) + 100 b^2 + 7", "a = 27 (c - d) x", "b = a + a + a + a + a"}
	for _, lanes := range []int{1, 2, 4} {
		list, _, weights := compile(lines, []string{"a", "b"}, []string{"a", "b"}, []int{4, 3}, 0, 4, lanes)
		room, weight := map[int]int{0: 5, 1: 3, givenAt: 2}, map[int]int{0: 4, 1: 3, givenAt: 1}
		played(t, list, room, weight)
		const c, p = 11*11 - 45, 1<<31 - 1
		if a := (27*(c-(907-5*c))*2 + p) % p; room[0] != a || room[1] != 5*a%p || weights[0] != weight[0] || weights[1] != weight[1] || weight[1] > 4 {
			t.Error(lanes, room, weights)
		}
	}
}

// Marks hold products back to their rounds, and the counts are those of the catalogue.
func TestRounds(t *testing.T) {
	state := strings.Fields("X N Z L")
	list, _, _ := compile([]string{"X N Z L = win16-add-13r4-sq6 X N Z L x n"}, state, state, []int{1, 1, 1, 1}, 0, 4, 4)
	count := map[any]int{}
	for _, x := range list {
		count[x[0]]++
	}
	if count["MUL"] != 7 || count["SQR"] != 6 {
		t.Error(count)
	}
}

func TestRefusedFormulas(t *testing.T) {
	for _, line := range []string{"a = b c", "a = a x) + n", "a = a x +", "a = a x - - n", "a b = a x", "a = (a x", "a = dbl-tangent-4m4s a a a a"} {
		func() {
			defer func() {
				if recover() == nil {
					t.Error(line)
				}
			}()
			compile([]string{line}, []string{"a"}, []string{"a"}, []int{1}, 0, 4, 1)
		}()
	}
}

// In the note, the programs are those of the catalogue.
func TestCatalogue(t *testing.T) {
	ours, _ := filepath.Glob("gen/chains/*.formula")
	programs := regexp.MustCompile("(?ms)^(macro|program) .*?\nend|^(in|where|out|unless) .*?$")
	for _, name := range ours {
		theirs, _ := filepath.Glob("../../formulas/catalogue/*/" + filepath.Base(name))
		if len(theirs) == 0 {
			t.Skip("no catalogue")
		}
		a, _ := os.ReadFile(name)
		b, _ := os.ReadFile(theirs[0])
		if strings.Join(programs.FindAllString(string(a), -1), "") != strings.Join(programs.FindAllString(string(b), -1), "") {
			t.Error(name)
		}
	}
}
