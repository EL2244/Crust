package main

import (
	"fmt"
	"os"
	"strings"
	"testing"
)

// TestWideFactors asks that tests/field_test.c tries each pair of sums that a round multiplies.
func TestWideFactors(t *testing.T) {
	text, err := os.ReadFile("tests/field_test.c")
	if err != nil {
		t.Fatal(err)
	}
	for _, r := range append(twiceRounds[:len(twiceRounds):len(twiceRounds)], stepRounds...) {
		a, b := strings.Fields(r.a), strings.Fields(r.b)
		for lane := range a {
			terms, minusA, minusB := len(summands(a[lane]))+len(summands(b[lane])), strings.Count(a[lane], "-"), strings.Count(b[lane], "-")
			want := fmt.Sprintf("{%d, %d, %d, %d}", len(summands(b[lane]))-minusB, minusB, len(summands(a[lane]))-minusA, minusA)
			if terms > 2 && !strings.Contains(string(text), want) {
				t.Error(want)
			}
		}
	}
}
