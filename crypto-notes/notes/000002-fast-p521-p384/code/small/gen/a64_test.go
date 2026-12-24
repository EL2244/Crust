package main

import "testing"

// stops runs each function, which has to panic.
func stops(t *testing.T, wrong map[string]func()) {
	for name, run := range wrong {
		func() {
			defer func() {
				if e := recover(); e != nil {
					t.Log(name, ": ", e)
				} else {
					t.Error(name, " goes through")
				}
			}()
			run()
		}()
	}
}

func TestShortLoads(t *testing.T) {
	wrong := map[string]func(){}
	for _, op := range []string{"ldrb w5, [{a}]", "ldrh w5, [{a}], #2", "ldursb x5, [{a}, #-1]", "ldr w5, [{a}, x5]",
		"ldr w5, [{a}], #4", "nop\n\tldrsw x5, [{a}, #4]!", "ldp w5, w6, [{a}], #8", "ldpsw x5, x6, [{a}], #8",
		"ldr w5, [{a}, #0x10]!"} {
		wrong[op] = func() { printA64(&file{}, op) }
	}
	stops(t, wrong)
	printA64(&file{}, "ldr w5, [{a}, #4]")
	printA64(&file{}, "ldr x5, [{a}], #8")
}

func TestClash(t *testing.T) {
	for _, c := range []struct {
		a, b string
		want bool
	}{
		{"str q0, [sp, #16]", "ldr w0, [sp, #31]", true}, {"str q0, [sp, #16]", "ldr w0, [sp, #32]", false},
		{"str d0, [sp, #16]", "ldr w0, [sp, #23]", true}, {"str d0, [sp, #16]", "ldr w0, [sp, #24]", false},
		{"str x0, [sp, #16]", "ldr w0, [sp, #23]", true}, {"str x0, [sp, #16]", "ldr w0, [sp, #24]", false},
		{"str w0, [sp, #16]", "ldr w0, [sp, #19]", true}, {"str w0, [sp, #16]", "ldr w0, [sp, #20]", false},
		{"stp x0, x1, [sp]", "ldr w0, [sp, #15]", true}, {"ldr x0, [sp]", "ldr x1, [sp]", false},
		{"str x0, [sp]\n\tldr x0, [sp, #8]\n\tldr x0, [sp, #16]", "str x1, [sp, #16]", true},
	} {
		if clash(c.a, c.b) != c.want || clash(c.b, c.a) != c.want {
			t.Error(c)
		}
	}
}

func TestSchedulesRefuse(t *testing.T) {
	follow := func(op string) func() { return func() { effects(op) } }
	pieces := func(store, load string) func() {
		return func() {
			_, s := new(plan).sides()
			x := &planned{extent: between(0, 1)}
			s.store(store, s.places(0), x, x)
			s.load(load, []*planned{{}, {}}, s.places(0))
		}
	}
	stops(t, map[string]func(){
		"after":  follow("ldr q0, [x1], #16"),
		"before": follow("ldr q0, [x1, #16]!"),
		"orr":    follow("orr v0.4s, #1"),
		"fp":     follow("ldr x5, [fp, #16]"),
		"lr":     follow("ldr x5, [lr]"),
		"zero":   follow("ldp xzr, x5, [x1]"),
		"zero 2": follow("ldp x5, xzr, [x1]"),
		"second": follow("adds x1, x1, x1\n\tsub x2, x2, x2"),
		"halves": pieces("stp x@, x@", "ldpsw x@, x@"),
		"whole":  pieces("stp w@, w@", "ldp x@, x@"),
	})
	pieces("stp w@, w@", "ldpsw x@, x@")()
	if between(0, 1).or(extent{}).lo != nil || (extent{}).or(between(0, 1)).lo != nil {
		t.Error("a value without ends has some")
	}
}
