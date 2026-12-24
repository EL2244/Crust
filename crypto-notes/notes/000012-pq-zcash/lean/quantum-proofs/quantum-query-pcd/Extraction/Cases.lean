import Extraction.Nodes
/-! Step (4): the cases. -/
open Finset Classical Matrix LowDegreeOracle
noncomputable section
namespace QueryPcd
variable {F Φ Y Ty Sym Blk Ix St Wit Cl Co Pt W Dig N Cu C : Type} [Field F] [AddCommGroup Φ] [Module F Φ] [AddCommGroup Y]
  [Module F Y] [Fintype Y] [PartialOrder Ty] [Fintype Blk] [DecidableEq Blk] [Fintype C]
namespace Sys
variable (S : Sys F Φ Y Ty Sym Blk Ix St Wit Cl Co Pt W Dig N Cu C)
variable {S} {D : DB S.cl Y} {lg : Finset W} {q0 : Db W Y} {ts : List (W × Finset Y)} {nd top : Nd W Y (Kid St Cl W Blk Co)} {η : ℝ}
lemma under_sub {a i} (h : S.under D a i ≠ none) : S.under D a i = D i ∧ ∃ p w, S.walk D a p = some w ∧ i = some w := by
  unfold under at h ⊢
  split_ifs at h ⊢ with c
  · obtain ⟨p, -, c⟩ := c; exact ⟨rfl, p, c⟩
  · exact absurd rfl h
lemma settled (nc : S.Z.M.NoColl (S.q D)) (a : W) :
    Fmt1.Settled S.Z.M (S.q (S.under D a)) (S.q D) fun w => ∃ p, S.walk D a p = some (S.Z.hd w) := by
  refine ⟨fun w y h => (q_congr fun _ => (under_sub (q_some h).2).1).symm.trans h, fun w y h => ?_, ?_⟩
  · obtain ⟨-, p, x, b, c⟩ := under_sub (q_some h).2
    exact ⟨p, c ▸ b⟩
  · rintro w t w' ⟨p, b⟩ c
    have hw := (child_hd c).1
    obtain ⟨d, s, i⟩ := c
    have k := (walk_snoc b).trans (seek_child nc ⟨d, by rwa [S.Z.slot_hd], i⟩)
    refine ⟨d, s, ?_⟩
    unfold Fmt1.Inv
    rwa [q_congr (D := D) fun _ => by rw [hw]; exact if_pos ⟨_, by simp, _, k, rfl⟩]
lemma tau_eq (nc : S.Z.M.NoColl (S.q D)) {sk} (k : S.Z.M.ChHeads (S.q D) sk) :
    S.Z.M.ChHeads (S.q (S.under D sk.top)) sk ∧ S.tau D sk.top = some (S.Z.M.tr (S.q D) (S.cv D) sk) := by
  have x : ∃ p, S.walk D sk.top p = some (S.Z.hd sk.top) := ⟨[], by rw [S.Z.round_hd _ k.round]; rfl⟩
  have k0 := ((settled nc sk.top).chHeads k x (S.cv D)).1
  refine ⟨k0, ?_⟩
  rw [tau, parse, (settled nc sk.top).parseHeads nc k x]
  unfold Fmt1.tr
  rw [Pre.recoin_congr (k0.blw.imp ?_)]
  rintro a ⟨r, y, hy⟩
  funext i
  have := (under_sub (q_some hy).2).1
  rw [S.Z.round_hd a r] at this
  rw [cv, cv, q_congr (D := D) fun _ => by rwa [S.Z.hd_blk a i r]]
lemma noColl (h : ¬ S.Coll D) : S.Z.M.NoColl (S.q D) := fun t d w w' w0 s ⟨a, y, b, c⟩ ⟨a', y', b', c'⟩ => by_contra fun n =>
  h ⟨w, w', y, y', n, S.Z.head_ty _ _ _ (a ▸ s), S.Z.head_ty _ _ _ (a' ▸ s), a.trans a'.symm, b, b', c.trans c'.symm⟩
lemma unprog (nc : S.Z.M.NoColl (S.q D)) (br : ¬ S.Broken lg D) {sk} (k : S.Z.M.ChHeads (S.q D) sk) (np : sk.first ∉ lg) : sk.top ∉ lg := by
  induction k with
  | start => exact np
  | next k l d ih =>
    intro m
    refine br ⟨_, m, d, fun ⟨a0, m0, y, l0⟩ => ih np ?_⟩
    rwa [(l.uniq nc l0).1]
lemma avoids (nc : S.Z.M.NoColl (S.q D)) (am : ¬ ∃ w, S.Z.hd w = w ∧ S.AimAt D w) {sk} (k : S.Z.M.ChHeads (S.q D) sk) (x)
    (hx : S.Z.hd x = sk.top) : x ∉ S.Z.Lc.R' (S.Z.O.J (S.Z.M.tr (S.q D) (S.cv D) sk)) := by
  intro m
  have sl : S.Z.M.slot x = S.Z.M.slot sk.top := by rw [← S.Z.slot_hd, hx]
  rcases S.Z.O.lag (S.Z.M.tr (S.q D) (S.cv D) sk) with e | ⟨p0, ρ, mm, e, s⟩ | ⟨t, tt, o, s⟩
  · rw [e] at m; exact LRun.R'_empty _ m
  · cases k with
    | start => cases e
    | @next p y a k l d =>
      obtain ⟨rfl, rfl, _⟩ := Pre.next.inj e
      refine am ⟨_, S.Z.round_hd _ k.round, y, l.1, x, ?_, sl ▸ l.2.2⟩
      rw [Jl, if_neg (by rcases k.round with r | r <;> rw [r] <;> simp), (tau_eq nc k).2]
      exact S.Z.Lc.R'_mono _ _ s m
  · rw [Fmt1.tr_top] at o s
    obtain ⟨w, c⟩ := Fmt1.child_of_read o
    rw [Fmt1.read_child nc c] at s
    have hh := (child_hd c).1
    obtain ⟨σ, s1, rfl, y, o, rfl⟩ := c
    refine am ⟨w, hh, y, o, x, ?_, sl ▸ s1⟩
    rw [Jl, if_pos (S.Z.tree_kind w tt), (settled nc w).read ⟨[], by rw [hh]; rfl⟩]
    exact S.Z.Lc.R'_mono _ _ s m
variable (S D lg q0 η) in
structure Inv (nd : Nd W Y (Kid St Cl W Blk Co)) : Prop where
  ts : ∀ t ∈ nd.ts, ¬ S.App t.1 ∧ P (· ∈ t.2) ≤ η
  up : S.Pass D nd.up
  wired : ∀ k ∈ nd.kids, ∀ q : Db W Y, (∀ t ∈ nd.ts, ∃ y ∈ t.2, q t.1 = some (S.Z.o t.1 + y)) → S.Z.Accept q k.1 k.2.1 k.2.2.1 k.2.2.2
  index : S.Pass D nd.ts → q0.Sub (S.q D) ∧ ∀ k ∈ nd.kids, S.Z.Indexed (S.q D) S.ixs (S.Z.key k.1)
  cyc : ∀ s ∈ nd.seen, ∀ ω, S.Z.hd ω = ω → ω ∉ lg → Tested nd.ts ω → S.Pass D nd.ts → Relation.TransGen (S.Edge lg D) s ω
  pins : ∀ t ∈ nd.ts, ∀ a i, ∀ y ∈ t.2, ∀ y' ∈ t.2, S.Z.M.Round a → t.1 = S.Z.blk i a → S.Z.kp a (S.Z.o t.1 + y) = S.Z.kp a (S.Z.o t.1 + y')
lemma mem_tests {c t} (h : t ∈ S.tests c) : ∃ g ∈ S.Z.O.gates c, ¬ S.App t.1 ∧ g.1 = S.Z.Lc.cube t.1 ∧ t.2 = univ.filter g.2 := by
  obtain ⟨g, m, e⟩ := List.mem_filterMap.1 h
  split_ifs at e with c
  cases e
  exact ⟨g, m, c.choose_spec.1, c.choose_spec.2, rfl⟩
lemma tests_mem {c g w} (m : g ∈ S.Z.O.gates c) (n : ¬ S.App w) (e : g.1 = S.Z.Lc.cube w) : (w, univ.filter g.2) ∈ S.tests c := by
  have x : ∃ w, ¬ S.App w ∧ g.1 = S.Z.Lc.cube w := ⟨w, n, e⟩
  refine List.mem_filterMap.2 ⟨g, m, ?_⟩
  rw [dif_pos x, S.Z.Lc.e_inj (congrArg S.Z.Lc.ev (x.choose_spec.2.symm.trans e))]
lemma Reach.inv (hδ : S.Z.O.δ ≤ η) (h0 : S.Inv D lg q0 η top) (r : S.Reach D lg q0 top nd) : S.Inv D lg q0 η nd := by
  induction r with
  | top => exact h0
  | @step nd k p _ o m n f g ih =>
    have rd := f.1.rd
    have hd := S.Z.round_hd _ (parse_round rd.2.2.2.1)
    refine ⟨fun t m => ⟨(mem_tests m).choose_spec.2.1, test_den hδ m⟩, fun t m => (List.mem_append.1 m).elim (o.1 t) (ih.up t),
      fun k' m' q hq => (S.wired _ _ g.1 k' m').2 q fun γ a w b c => ?_, fun _ => ⟨(ih.index o.1).1, fun k' m' => ?_⟩,
      fun s hs ω h1 h2 h3 h4 => ?_, fun t m a i y hy y' hy' r e => ?_⟩
    · obtain ⟨y, b, c⟩ := hq _ (tests_mem a b c)
      exact ⟨y, c, (mem_filter.1 b).2⟩
    · rw [(S.wired _ _ g.1 k' m').1]; exact (ih.index o.1).2 k m
    · have E : S.Edge lg D k.2.2.1 ω := by
        obtain ⟨t, m, e⟩ := h3
        obtain ⟨t', ft⟩ := Option.isSome_iff_exists.1 ((List.find?_isSome (p := fun t => decide (t.1 = ω))).2 ⟨t, m, by simpa using e⟩)
        exact ⟨o.1.ent rd.2.2.1, hd, h1, h2, t', ⟨p, rd.2.2.2.1, ft⟩, h4 _ (List.mem_of_find?_eq_some ft)⟩
      rcases List.mem_cons.1 hs with rfl | hs
      · exact .single E
      · exact (ih.cyc s hs _ hd rd.2.1 rd.2.2.1 o.1).tail E
    · obtain ⟨γ, b, -, c, d⟩ := mem_tests m
      rw [d] at hy hy'
      rw [e]; exact S.pins _ _ _ g.1 γ b a i y y' r (e ▸ c) (mem_filter.1 hy).2 (mem_filter.1 hy').2
/-- in a clean database the comparisons pass -/
lemma Inv.good (I : S.Inv D lg q0 η nd) (ps : S.Pass D nd.ts) (cln : ¬ S.Unc lg D) {k} (m : k ∈ nd.kids) :
    S.Good D lg q0 nd (fun _ _ => True) k := by
  simp only [Unc, Unc0, not_or] at cln
  obtain ⟨⟨c1, c2, c3⟩, c4⟩ := cln
  have nc := noColl c1
  let q1 : Db W Y := fun w => if Tested nd.ts w then S.q D w else none
  have q1s : ∀ {w y}, q1 w = some y → Tested nd.ts w ∧ S.q D w = some y := fun h => by
    simp only [q1] at h; split_ifs at h with c; exact ⟨c, h⟩
  have sb : q1.Sub (S.q D) := fun _ _ h => (q1s h).2
  obtain ⟨sk, p', k1, e, ⟨y, a3⟩, b1, b2, a4, a6, a7⟩ := I.wired k m q1 fun t mt => by
    obtain ⟨y, b, c⟩ := ps t mt
    exact ⟨y, b, by simp only [q1]; rw [if_pos ⟨t, mt, rfl⟩, c]⟩
  have kD := k1.mono sb
  refine ⟨(q1s a3).1, ?_⟩
  replace a4 := Fmt1.rel_sub nc (Fmt1.rel_mono sb a4)
  by_cases np : sk.first ∈ lg
  · refine .inl ⟨sk, e ▸ (tau_eq nc kD).1, e, np, fun x' u => S.H.injx _ _ (S.Z.M.read (S.q D) sk.first) ?_
      ((u.mono (I.index ps).1).sub nc)⟩
    have := a4.first
    rw [Pre.first_map, Pre.first_recoin] at this
    exact fun pos s h => this _ _ (S.H.reads _ _ _ _ a6 pos s h)
  have co : ∀ a, S.Z.Coins q1 k.2.2.2 a → S.cv D a = k.2.2.2 a := fun a c => funext fun i => by
    obtain ⟨y, c1, c2⟩ := c i
    rw [cv, (q1s c1).2]; exact c2
  have rc := Pre.recoin_congr (b1.imp co)
  have rds : ∀ sk, S.Z.M.ChHeads q1 sk → sk.Below (S.Z.Coins q1 k.2.2.2) → S.Z.Coins q1 k.2.2.2 sk.top → (∃ y, q1 sk.top = some y) →
      sk.first ∉ lg → S.Rounds D lg nd.ts k.2.2.2 (S.Z.M.tr (S.q D) (S.cv D) sk) sk.top := fun sk k1 b1 b2 a3 np => by
    have rd : ∀ sk, S.Z.M.ChHeads q1 sk → S.Z.Coins q1 k.2.2.2 sk.top → (∃ y, q1 sk.top = some y) → sk.first ∉ lg →
        S.Rd D lg nd.ts k.2.2.2 (S.Z.M.tr (S.q D) (S.cv D) sk) sk.top := fun sk k1 b2 ⟨y, a3⟩ np =>
      ⟨(q_some (q1s a3).2).1, unprog nc c4 (k1.mono sb) np, (q1s a3).1, (tau_eq nc (k1.mono sb)).2,
        fun i => (q1s (b2 i).choose_spec.1).1, co _ b2, avoids nc c2 (k1.mono sb)⟩
    induction k1 with
    | start a => exact .start (rd _ (.start a) b2 a3 np)
    | next k0 l d ih =>
      have r := rd _ (.next k0 l d) b2 a3 np
      simp only [Fmt1.tr, Pre.recoin, Pre.map, co _ b1.2] at r ⊢
      exact .next (ih b1.1 b1.2 ⟨_, l.1⟩ np) r
  have R := rds sk k1 b1 (e ▸ b2) (e ▸ ⟨y, a3⟩) np
  rw [e] at R
  refine .inr ⟨fun s => c3 ⟨_, I.cyc _ s _ (e ▸ S.Z.round_hd _ k1.round) R.rd.2.1 (q1s a3).1 ps⟩, _, ⟨R, p', a6, by
    rwa [Fmt1.tr, rc], fun pos sy hs => ?_⟩, trivial⟩
  have pl : ¬ S.Z.plain := fun c => by rw [S.Z.plain_ok c] at hs; cases hs
  obtain ⟨w', a7, a8⟩ := a7.resolve_left pl
  obtain ⟨r, r1, r2⟩ := ((I.index ps).2 k m).resolve_left pl (S.Z.which k.1)
  obtain ⟨w', b1, rfl⟩ := r2 pos sy hs
  rw [Fmt1.tr, Pre.first_map, Pre.first_recoin]
  exact Fmt1.read_eq nc ((a7.mono sb).append (.cons ⟨_, a8, r1⟩ b1))
variable (S) in
def TrueIn (f : Φ →ₗ[F] Y) (nd : Nd W Y (Kid St Cl W Blk Co)) : Prop :=
  (∀ t ∈ nd.ts, f (S.Z.Lc.e t.1) ∈ t.2) ∧ ∀ k ∈ nd.kids, S.Z.O.tru f k.2.1
variable (S D lg) in
def NoW (f : Φ →ₗ[F] Y) (ts : List (W × Finset Y)) : Prop := ∀ w, w ∉ lg → S.Z.hd w = w → Tested ts w →
  ¬ S.BadAt (some w) (S.under D w) f (cellOf S.cl (S.π.r f) (some w))
lemma Inv.sound (I : S.Inv D lg q0 η nd) (ps : S.Pass D nd.ts) {f} (tr : S.TrueIn f nd) (nw : S.NoW D lg f nd.ts) {k p} (m : k ∈ nd.kids)
    (fi : S.Fine D lg nd.ts k p) : S.Z.O.Valid f (S.ixs (S.Z.which k.1)) k.1 (S.Z.O.Ext p) ∧
      ∀ g ∈ S.Z.O.gates (S.Z.O.Ext p), g.2 (f (S.Z.Lc.ev g.1)) := by
  obtain ⟨R, p', a1, a2, a3⟩ := fi
  have nb : ∀ p a, S.Rd D lg nd.ts k.2.2.2 p a → ¬ S.Z.O.Bad f p (k.2.2.2 a) := fun p a ⟨b1, b2, b3, b4, b5, b6, b7⟩ bad => by
    have r := parse_round b4
    by_cases mu : S.Z.mute a
    · exact S.Z.mute_ok a _ _ p f _ mu b4 bad
    refine nw a b2 (S.Z.round_hd a r) b3 ⟨a, p, rfl, b1, b4, b7, ?_⟩
    convert bad using 2 with i
    obtain ⟨t, mt, e⟩ := b5 i
    obtain ⟨y, c1, c2⟩ := ps t mt
    have := I.pins t mt a i _ (tr.1 t mt) y c1 r e
    rw [← b6, cv, ← e, c2, Option.getD_some, ← this, PCDBlocks.kp, if_neg mu, e, val, dif_pos (S.cl_blk r b1 i), cellOf, S.r_eq]
  have cl : ∀ p a, S.Rounds D lg nd.ts k.2.2.2 p a → Clean1 (S.Z.O.Bad f) p := fun p a R => by
    induction R with
    | start => exact .start _
    | next R _ ih => exact .next _ _ ih (nb _ _ R.rd)
  exact S.Z.O.sound f _ _ _ p' p _ a1 a2 a3 (cl _ _ R) (nb _ _ R.rd) (tr.2 k m)
lemma Reach.true (hδ : S.Z.O.δ ≤ η) (h0 : S.Inv D lg q0 η top) {f} (t0 : S.TrueIn f top) (r : S.Reach D lg q0 top nd)
    (nw : S.NoW D lg f nd.up) : S.TrueIn f nd := by
  induction r with
  | top => exact t0
  | step r o m n fi g ih =>
    obtain ⟨a, b⟩ := (r.inv hδ h0).sound o.1 (ih fun w c d ⟨t, mt, e⟩ => nw w c d ⟨t, List.mem_append_right _ mt, e⟩)
      (fun w c d ⟨t, mt, e⟩ => nw w c d ⟨t, List.mem_append_left _ mt, e⟩) m fi
    refine ⟨fun t mt => ?_, (S.valid _ _ _ _ a).2⟩
    obtain ⟨γ, c, -, d, e⟩ := mem_tests mt
    rw [e, Locator.e, ← d]; exact mem_filter.2 ⟨mem_univ _, b γ c⟩
end Sys
end QueryPcd
