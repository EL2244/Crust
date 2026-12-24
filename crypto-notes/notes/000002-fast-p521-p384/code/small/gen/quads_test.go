package main

import "testing"

func TestQuadsRefuse(t *testing.T) {
	for text, why := range map[string]string{"a := x*x": "waits", "a ~ x*x": "waits", "a = x*x + x*y": "two products", "a, b, c, d, e ~ x, x, x, x, x": "five",
		"_, a = x*x, y*y": "without a name", "a = x*w": "no value", "a = half(x)": "no value", "there: a = x*x": "no such", "held: mul: a ~ x": "two words", "held: a = x": "no such"} {
		refuses(t, why, func() {
			m := windows521v()
			m.lines().elements(text, tallies{"x": m.point.lane(0), "y": m.point.lane(1)})
		})
		refuses(t, why, func() {
			var m fpPlan
			m.lines(nil).elements(text, fpElements{"x": m.unity(), "y": m.unity()})
		})
	}
	refuses(t, "all lanes", func() { new(fpPlan).lines(nil).quads("a, b ~ x, x", nil) })
}
