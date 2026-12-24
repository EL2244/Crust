import Honest.FDef
/-! Fit, symbols and long openings on true shares; echoes and spreads of honest teams. -/
namespace Threshold.Moulin.Hon
open E2E hiding Head
open E2E.RO E2E.Hon Fields MM Spec Classical
open MM.Share (groups)
open Sig.Assemble (toq matVec)
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
noncomputable section
open E2E.PB.Alg (tab_len tab_getD tab_congr)

theorem fo_nodup {l : List Place} (h : l.Pairwise (· < ·)) : l.Nodup := h.imp fun h e => by subst e; exact Nat.lt_irrefl _ h
theorem grp_S {R : Par} (h : R.Ok) : Grp R.S R.f :=
  ⟨fo_nodup h.S_sorted, placePt_distinct (by decide) (fo_nodup h.S_sorted) (Or.inl h.S_old),
    placePt_distinct (by decide) (fo_nodup h.S_sorted) (Or.inl h.S_old), h.S_len⟩
theorem grp_N {R : Par} (h : R.Ok) (k : R.kind = .reshare) : Grp R.N R.f' :=
  have n := h.N_ok k
  ⟨fo_nodup n.2.1, placePt_distinct (by decide) (fo_nodup n.2.1) (Or.inr n.2.2.1),
    placePt_distinct (by decide) (fo_nodup n.2.1) (Or.inr n.2.2.1), n.2.2.2.1⟩
theorem fo_tab_self {α : Type} (l : List α) (z : α) : tab l.length (l.getD · z) = l :=
  List.ext_getElem (tab_len _ _) fun t h1 h2 => by
    simp only [tab, List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]
theorem fitVec_open {G f e v} (g : Grp G f) (h : FitVec f G e v) (len : Nat × Nat) :
    FitV f G e len ∧ valV G e len = ⟨tab len.1 (v.p.getD · 0), tab len.2 (v.q.getD · 0)⟩ := by
  have l : f + 1 ≤ G.length := by have := g.len; omega
  refine ⟨⟨fun n _ _ => (h.1 n).cons, fun n _ _ => (h.2 n).cons⟩, ?_⟩
  have a : tab len.1 (valAt ptP G fun j => (e j).p) = tab len.1 (v.p.getD · 0) :=
    tab_congr fun n _ => ((h.1 n).eq_interp g.dp l).symm
  have b : tab len.2 (valAt ptQ G fun j => (e j).q) = tab len.2 (v.q.getD · 0) :=
    tab_congr fun n _ => ((h.2 n).eq_interp g.dq l).symm
  unfold valV; rw [a, b]
theorem fitVec_val {G f e v} (g : Grp G f) (h : FitVec f G e v) {len : Nat × Nat} (hv : v.Len len) : valV G e len = v := by
  rw [(fitVec_open g h len).2, ← hv.1, ← hv.2, fo_tab_self, fo_tab_self]
theorem fitVec_congr {G f e e' v} (h : FitVec f G e v) (he : ∀ j ∈ G, e' j = e j) : FitVec f G e' v :=
  ⟨fun t => (h.1 t).congr fun j hj => by simp only [he j hj], fun t => (h.2 t).congr fun j hj => by simp only [he j hj]⟩
theorem fitVec_form (E : Env) {G f} {o key : Place → Sec} {a b : Sec} (ho : FitS f G o a) (hk : FitS f G key b) (w : What) (hw : w.flat) :
    FitVec f G (fun j => form E (o j) (key j) w) (form E a b w) :=
  ⟨fun t => (E2E.PB.form_fit E ho hk w hw t).1, fun t => (E2E.PB.form_fit E ho hk w hw t).2⟩

section gen
variable {F : Type} [Lean.Grind.Field F] {pt : Place → F} {G : List Place} {f : Nat}
theorem fo_syms {e : Place → List F} {v : List F} {n : Nat} (h : ∀ t, Fit pt f G (fun j => (e j).getD t 0) (v.getD t 0))
    (he : ∀ i ∈ G, (e i).length = n) (hv : v.length = n) (y : F) (t : Nat) :
    Fit pt f G (fun i => (tab (groups f (e i).length) fun g => Share.sym f (e i).length ((e i).getD · 0) g y).getD t 0)
      ((tab (groups f v.length) fun g => Share.sym f v.length (v.getD · 0) g y).getD t 0) := by
  rw [hv, tab_getD]
  by_cases c : t < groups f n
  · rw [if_pos c]
    exact (Share.sym_fit (n := n) (sh := fun t i => (e i).getD t 0) (fun t _ => h t) t y).congr fun i hi => by
      simp only [he i hi, tab_getD, if_pos c]
  · rw [if_neg c]
    exact (Fit.const pt f G 0).congr fun i hi => by simp only [he i hi, tab_getD, if_neg c]
theorem fo_fit (v : List F) (t : Nat) :
    Fit pt f G (fun j => (tab (groups f v.length) fun g => Share.sym f v.length (v.getD · 0) g (pt j)).getD t 0)
      ((tab (groups f v.length) fun g => Share.sym f v.length (v.getD · 0) g 0).getD t 0) := by
  by_cases c : t < groups f v.length
  · refine ⟨fun y => Share.sym f v.length (v.getD · 0) t y, IsPoly.of_coeffs (f + 1) _, fun i _ => ?_, ?_⟩ <;>
      simp only [tab_getD, if_pos c]
  · simp only [tab_getD, if_neg c]; exact Fit.const pt f G 0
theorem fo_read (hd : Distinct pt G) (hl : f + 1 ≤ G.length) (v : List F) {e : Place → List F}
    (he : ∀ j ∈ G, ∃ r, e j = (tab (groups f v.length) fun g => Share.sym f v.length (v.getD · 0) g (pt j)) ++ r) :
    readLong pt f G e v.length = v := by
  refine Eq.trans (tab_congr fun t ht => ?_) (fo_tab_self v 0)
  have hg := Share.div_lt_groups (f := f) ht
  have k : ∀ j ∈ G, (e j).getD (t / (f + 1)) 0 =
      lsum (List.range (f + 1)) fun r => Share.padv v.length (v.getD · 0) ((f + 1) * (t / (f + 1)) + r) * pt j ^ r := fun j hj => by
    obtain ⟨r, e1⟩ := he j hj
    rw [e1, List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [tab_len]; exact hg), ← List.getD_eq_getElem?_getD, tab_getD, if_pos hg]
    rfl
  have ex : ∃ c : Nat → F, ∀ j ∈ G, (e j).getD (t / (f + 1)) 0 = lsum (List.range (f + 1)) fun r => c r * pt j ^ r := ⟨_, k⟩
  unfold coefs
  rw [dif_pos ex]
  have := Share.secondRound_coeffs (S := G) (H := G) (Q := fun j => (e j).getD (t / (f + 1)) 0) (c := choose ex) hd (fun _ h => h) hl
    ⟨_, fun _ _ => rfl, choose_spec ex⟩ k _ (Nat.mod_lt t (by omega))
  rw [this, Nat.div_add_mod]
  simp only [Share.padv, ht, if_true]
theorem fo_append {e e' : Place → List F} {v v' : List F} {n : Nat} (h : ∀ t, Fit pt f G (fun j => (e j).getD t 0) (v.getD t 0))
    (h' : ∀ t, Fit pt f G (fun j => (e' j).getD t 0) (v'.getD t 0)) (he : ∀ i ∈ G, (e i).length = n) (hv : v.length = n) (t : Nat) :
    Fit pt f G (fun j => (e j ++ e' j).getD t 0) ((v ++ v').getD t 0) := by
  by_cases c : t < n
  · have z : (v ++ v').getD t 0 = v.getD t 0 := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (hv ▸ c)]
    rw [z]
    exact (h t).congr fun i hi => by simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left ((he i hi) ▸ c)]
  · have c' : n ≤ t := by omega
    have z : (v ++ v').getD t 0 = v'.getD (t - n) 0 := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (hv ▸ c'), hv]
    rw [z]
    exact (h' (t - n)).congr fun i hi => by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right ((he i hi) ▸ c'), he i hi]
end gen

/-- The symbols for j of shares are shares of the symbols for j. -/
theorem fitVec_syms {G f e v} {len : Nat × Nat} (h : FitVec f G e v) (he : ∀ i ∈ G, (e i).Len len) (hv : v.Len len) (j : Place) :
    FitVec f G (fun i => syms f (e i) j) (syms f v j) :=
  ⟨fo_syms (e := fun i => (e i).p) h.1 (fun i hi => (he i hi).1) hv.1 _, fo_syms (e := fun i => (e i).q) h.2 (fun i hi => (he i hi).2) hv.2 _⟩
theorem syms_len (f : Nat) {v : Vec} {len : Nat × Nat} (hv : v.Len len) (j : Place) : (syms f v j).Len (groups f len.1, groups f len.2) :=
  ⟨(tab_len _ _).trans (by rw [hv.1]), (tab_len _ _).trans (by rw [hv.2])⟩
/-- The symbols of one vector fit, and give it back. -/
theorem syms_fit {G f} (v : Vec) : ∃ w, FitVec f G (fun j => syms f v j) w ∧ w.Len (groups f v.p.length, groups f v.q.length) :=
  ⟨⟨tab (groups f v.p.length) fun g => Share.sym f v.p.length (v.p.getD · 0) g 0,
    tab (groups f v.q.length) fun g => Share.sym f v.q.length (v.q.getD · 0) g 0⟩, ⟨fo_fit v.p, fo_fit v.q⟩, tab_len _ _, tab_len _ _⟩
theorem readP_syms {G f} (g : Grp G f) (v : Vec) {e : Place → List FP} (he : ∀ j ∈ G, ∃ r, e j = (syms f v j).p ++ r) :
    readLong ptP f G e v.p.length = v.p := fo_read g.dp (by have := g.len; omega) v.p he
theorem readQ_syms {G f} (g : Grp G f) (v : Vec) {e : Place → List Fq} (he : ∀ j ∈ G, ∃ r, e j = (syms f v j).q ++ r) :
    readLong ptQ f G e v.q.length = v.q := fo_read g.dq (by have := g.len; omega) v.q he
/-- Shares side by side. -/
theorem fitVec_append {G f e e' v v'} {n n' : Nat × Nat} (h : FitVec f G e v) (h' : FitVec f G e' v') (he : ∀ i ∈ G, (e i).Len n) (hv : v.Len n) :
    FitVec f G (fun i => ⟨(e i).p ++ (e' i).p, (e i).q ++ (e' i).q⟩) ⟨v.p ++ v'.p, v.q ++ v'.q⟩ :=
  have _ := n'
  ⟨fo_append (e := fun i => (e i).p) (e' := fun i => (e' i).p) h.1 h'.1 (fun i hi => (he i hi).1) hv.1,
   fo_append (e := fun i => (e i).q) (e' := fun i => (e' i).q) h.2 h'.2 (fun i hi => (he i hi).2) hv.2⟩
theorem lowOf_fit {G f} {o : Place → Sec} {a : Sec} (hp : ∀ n, n < pv → Fit ptP f G (fun i => (o i).p n) (a.p n))
    (hq : ∀ n, Fit ptQ f G (fun i => (o i).q n) (a.q n)) : FitS f G (fun i => lowOf (o i)) (lowOf a) := by
  refine ⟨fun n => ?_, hq⟩
  by_cases c : n < pv
  · simp only [lowOf, if_pos c]; exact hp n c
  · simp only [lowOf, if_neg c]; exact Fit.const _ _ _ _

theorem fo_lookup (l : List Place) (g : Place → Bytes) (j : Place) :
    ((l.map fun a => (a, g a)).lookup j).getD [] = if j ∈ l then g j else [] := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.lookup_cons]
    by_cases c : j = a
    · subst c; simp
    · have : (j == a) = false := by simpa using c
      simp only [this, ih, List.mem_cons, c, false_or]
theorem fo_octs (b : Big) (n : Nat) : Octs n (b.take n) :=
  ⟨tab_len _ _, fun x hx => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx
    unfold Big.byte; split
    · exact Fin.isLt _
    · decide⟩
variable (o : Ops) (U : Setup)
theorem fo_tags {G f P} (T : Team U G f P) {i : Place} (hi : i ∈ G) (th : Y) (nm : Tn) (x : Place → Vec) :
    tagsFor o U (P i) th nm x = (G.filter (· ≠ i)).map fun j => (j, tag o (P i) th nm i j j (x j)) := by
  obtain ⟨a, b, _⟩ := T.me i hi
  unfold Spec.tagsFor Spec.mkTags
  rw [b, a, List.map_map]; rfl
theorem tagsFor_look {G f P} (T : Team U G f P) (g : G.Nodup) {i j : Place} (hi : i ∈ G) (th : Y) (nm : Tn) (x : Place → Vec) :
    ((tagsFor o U (P i) th nm x).lookup j).getD [] = if j ∈ G ∧ j ≠ i then tag o (P i) th nm i j j (x j) else [] := by
  have _ := g
  rw [fo_tags o U T hi, fo_lookup]
  simp only [List.mem_filter, decide_eq_true_eq]
theorem tagsFor_form {G f P} (T : Team U G f P) {i : Place} (hi : i ∈ G) (th : Y) (nm : Tn) (x : Place → Vec) :
    (tagsFor o U (P i) th nm x).map (·.1) = G.filter (· ≠ i) ∧ ∀ y ∈ tagsFor o U (P i) th nm x, Octs 32 y.2 := by
  rw [fo_tags o U T hi]
  refine ⟨by rw [List.map_map]; exact List.map_id' _, fun y hy => ?_⟩
  obtain ⟨j, _, rfl⟩ := List.mem_map.1 hy
  exact fo_octs _ _
theorem fo_judge {a : At} {nm} {pre : Prop} {ok e len} (hp : pre) (hf : FitV a.f a.G e len) (hC : ∀ j, a.C j = true)
    (h : ∀ j ∈ a.G, j ≠ a.i → ok j = true) : a.judge [] nm pre ok e len = .ok e := by
  unfold At.judge
  rw [if_neg (not_not_intro hp), List.filter_eq_nil_iff.2 fun j hj => by
    simp only [decide_eq_true_eq]; exact fun q => q.2 ⟨h j hj q.1, .inl (hC j)⟩]
  exact if_pos hf
theorem fo_check {G f P} (T : Team U G f P) {i j : Place} (hj : j ∈ G) (hi : i ∈ G) (ne : i ≠ j) {th nm} {e : Place → Vec} {tags : Place → Bytes}
    (h : tags i = tag o (P i) th nm i j j (e i)) : checks o (P j) th nm G e tags i = true := by
  have a := (T.me j hj).1
  unfold Spec.checks
  rw [decide_eq_true_eq, a]
  refine ⟨hi, ne, h.trans ?_⟩
  unfold tag
  rw [T.pk i hi j hj (Ne.symm ne)]
/-- An echo of true shares with true tags passes. Q is the process at j, in any later state with the same place, task and keys. -/
theorem echoIn_ok {G f P} (T : Team U G f P) (g : Grp G f) {j : Place} (hj : j ∈ G) {th : Y} {nm : Tn} {len : Nat × Nat} {e : Place → Vec} {v : Vec}
    (fit : FitVec f G e v) (he : ∀ i ∈ G, (e i).Len len) {x : RReply} (h1 : x.x.com.sum = .nil) (h2 : x.x.com.word = .none)
    (h3 : ∀ i, x.x.com.ents i = if i ∈ G then e i else .nil) (h4 : ∀ i ∈ G, i ≠ j → x.tags i = tag o (P i) th nm i j j (e i))
    (k : (Place → Vec) → Res) : echoIn o U (P j) th nm (e j) len x k = k x.x.com.ents := by
  obtain ⟨a, b, c⟩ := T.me j hj
  have ai : ((P j).at U).i = j := a
  have e3 : ∀ i ∈ G, x.x.com.ents i = e i := fun i hi => by rw [h3, if_pos hi]
  unfold Spec.echoIn
  rw [if_neg (not_not_intro (show Clean ((P j).at U).G x.x.com from fun i hi => by rw [h3, if_neg (b ▸ hi)]))]
  unfold At.echo
  rw [fo_judge]
  · rfl
  · refine ⟨by dsimp only; rw [h1]; exact ⟨rfl, rfl⟩, h2, fun i hi => ?_, ?_⟩
    · rw [b] at hi; dsimp only; rw [e3 i hi]; exact he i hi
    · rw [ai]; exact e3 j hj
  · rw [b, c]; exact (fitVec_open g (fitVec_congr fit e3) len).1
  · exact fun _ => rfl
  · intro i hi ne
    rw [b] at hi; rw [ai] at ne
    dsimp only; rw [b]
    exact fo_check o U T hj hi ne (by rw [e3 i hi]; exact h4 i hi ne)
/-- A spread of true shares with true tags passes, on the symbols for j. -/
theorem spreadIn_ok {G f P} (T : Team U G f P) (g : Grp G f) {j : Place} (hj : j ∈ G) {th : Y} {nm : Tn} {len : Nat × Nat} {e : Place → Vec} {v : Vec}
    (fit : FitVec f G e v) (he : ∀ i ∈ G, (e i).Len len) (hv : v.Len len) {x : RReply} (h1 : x.x.com.sum = .nil) (h2 : x.x.com.word = .none)
    (h3 : ∀ i, x.x.com.ents i = .nil) (h5 : ∀ i ∈ G, i ≠ j → x.x.prv.sym i = syms f (e i) j)
    (h4 : ∀ i ∈ G, i ≠ j → x.tags i = tag o (P i) th nm i j j (syms f (e i) j)) (k : (Place → Vec) → Res) :
    ∃ e', (∀ i ∈ G, e' i = syms f (e i) j) ∧ spreadIn o U (P j) th nm (e j) x k = k e' := by
  obtain ⟨a, b, c⟩ := T.me j hj
  have ai : ((P j).at U).i = j := a
  have e3 : ∀ i ∈ G, (if i = ((P j).at U).i then syms ((P j).at U).f (e j) ((P j).at U).i else x.x.prv.sym i) = syms f (e i) j := fun i hi => by
    rw [ai, c]
    by_cases q : i = j
    · rw [if_pos q, q]
    · rw [if_neg q, h5 i hi q]
  refine ⟨_, e3, ?_⟩
  unfold Spec.spreadIn
  rw [if_neg (not_not_intro (show Clean [] x.x.com from fun i _ => h3 i))]
  unfold At.spread
  dsimp only
  rw [fo_judge]
  · rfl
  · refine ⟨by rw [h1]; exact ⟨rfl, rfl⟩, h2, fun i hi ne => ?_⟩
    rw [b] at hi; rw [ai] at ne
    rw [h5 i hi ne, c, (he j hj).1, (he j hj).2]
    exact syms_len f (he i hi) j
  · have := (fitVec_open g (fitVec_congr (fitVec_syms fit he hv j) e3) (groups ((P j).at U).f (e j).p.length, groups ((P j).at U).f (e j).q.length)).1
    rw [← b, ← c] at this
    exact this
  · exact fun _ => rfl
  · intro i hi ne
    rw [b] at hi; rw [ai] at ne
    rw [b]
    exact fo_check o U T hj hi ne (by rw [h5 i hi ne]; exact h4 i hi ne)
end
end Threshold.Moulin.Hon
