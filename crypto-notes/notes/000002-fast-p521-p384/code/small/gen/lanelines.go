package main

import "slices"

// Lines of formulas (formula.go) on the sums of a program. A line with = is one step: a product, two products, a product
// less a sum (on P-521 a square or twice a product), or a sum that is carried. A line with ~ is a sum, which takes no
// instruction until a step reads it; with | the step before makes it, if the field can. Four products side by side are a
// round, one in each lane. Behind it "first:" and "second:" take a sum from the factors that the round has made.
type laneLines struct {
	*program
	now     map[string]sum
	round   func(left, right sum) (product, first, second sum)
	factors [2][4]sum // of the last round
	held    [2]sum
	last    sum // what the last step has made
}

// lines runs a text on the values given, which it updates.
func (m *program) lines(text string, now map[string]sum) map[string]sum {
	(&laneLines{program: m, now: now}).run(text)
	return now
}

func (p *laneLines) run(text string) {
	for _, l := range formulas(text) {
		l.knows("|", "first", "second")
		require(l.sign != ":=" && (l.hints == nil || l.sign == "~" && len(l.hints) == 1), "no such line in lanes: "+l.text)
		switch terms := l.terms(0); {
		case len(l.names) > 1:
			p.four(l)
		case l.has("|"):
			require(p.last != nil, "no step before: "+l.text)
			p.now[l.names[0]] = p.beside(p.last, p.sum(terms))
		case l.hints != nil:
			side, x := oneIf(l.has("second")), p.sum(terms)
			lane := slices.IndexFunc(p.factors[side][:], func(y sum) bool { return slices.Equal(x, y) })
			require(lane >= 0, "no such factor: "+l.text)
			p.now[l.names[0]] = p.held[side].lane(int64(lane))
		case l.sign == "~":
			p.now[l.names[0]] = p.sum(terms)
		default:
			p.last = p.step(terms, l.text)
			p.now[l.names[0]] = p.last
		}
	}
}

func (p *laneLines) sum(terms []monomial) sum {
	return algebra[sum]{
		value: func(call, name string) sum {
			require(call == "" && p.now[name] != nil, "no value: "+call+" "+name)
			return p.now[name]
		},
		product: func(a, b sum) sum { panic("a sum has no product") },
		added: func(c []int, x []sum) (total sum) {
			for i := range x {
				total = total.and(x[i].by(int64(c[i])))
			}
			return total
		},
	}.of(terms)
}

func (p *laneLines) both(t monomial) (a, b sum) {
	require(t.c == 1, "a step has no number in front of a product")
	a = p.sum(t.a)
	return a, p.sum(t.b)
}

func (p *laneLines) step(terms []monomial, text string) sum {
	products := 0
	for i, t := range terms {
		require(t.a == nil || i == products, "products come first: "+text)
		products += oneIf(t.a != nil)
	}
	if products == 0 {
		return p.carried(p.sum(terms))
	}
	twice := products == 1 && len(terms) > 1 && terms[0].c == 2 && p.stairs != nil
	terms[0].c -= oneIf(twice)
	a, b := p.both(terms[0])
	switch {
	case len(terms) == 1 && slices.Equal(a, b):
		return p.sqr(a)
	case len(terms) == 1:
		return p.mul(a, b)
	case products > 1:
		require(len(terms) == 2, "not one step: "+text)
		c, d := p.both(terms[1])
		return p.multiply("mul2", a, b, c, d)
	}
	rest := p.sum(terms[1:]).by(-1)
	if twice {
		return p.multiply("mulless", a, b, rest)
	} else if slices.Equal(a, b) {
		return p.multiply("sqrless", a, rest)
	}
	require(p.stairs == nil, "not one step: "+text)
	return p.multiply("lessmul", a, b, rest)
}

func (p *laneLines) four(l formulaLine) {
	require(len(l.names) == 4 && l.sign == "=", "a round has four lanes: "+l.text)
	var left, right, product sum
	for i := range 4 {
		t := l.terms(i)
		require(len(t) == 1 && t[0].a != nil, "a lane has one product: "+l.text)
		a, b := p.both(t[0])
		p.factors[0][i], p.factors[1][i] = a, b
		left, right = left.and(a.only(1<<i)), right.and(b.only(1<<i))
	}
	require(p.round != nil, "no rounds here: "+l.text)
	product, p.held[0], p.held[1] = p.round(left, right)
	for i, name := range l.names {
		p.now[name] = product.lane(int64(i))
	}
}
