import Gyre.Keyed.Quantum.Proof.RedrawFresh
/-! # A dealing in games 2 and 3 -/
noncomputable section
namespace Gyre.Keyed.Typed.Lifted
open Common Gyre.Circuit Gyre.Engine Classical Finset Function
open scoped BigOperators ENNReal
variable {p : Setup} {π : Primitives}
variable (enc : Use × Digest → Bytes)

/-- What the dealer does after it reads its streams. -/
def restOf (x : Proc p π) (sid : Digest) (M : Hellos p π) (o : Party p → Sigs p π) (k : (Party p → Key) × (Party p → Key))
    (s : Party p → Rows p Fq) : Code p π (Sent p π × Proc p π) := do
  let j := x.party; let r := rows x.job M
  let q : Rows p (Poly p) := fun t => through (listed M) j (s · t)
  let (w, d) ← parcels x sid M o k fun l t => (q t).at l - s l t
  let h : Head p := ⟨d, values (listed M) j (header r q (← gamma sid j d)).sigma⟩
  let σ ← signOn enc j .header (.head sid j h)
  pure (({ head := some (h, w), sigs := fun _ => σ } : Sent p π), ({ x with
    batch := some ⟨sid, M, {y | (o y.1 y.2).isSome}⟩, out := k.1, coins := k.2, own := some (h, w), mine := fun t => (q t).at j } : Proc p π))
/-- The dealer's reads of its streams, and the rest. -/
def bodyOf (x : Proc p π) (sid : Digest) (M : Hellos p π) (o : Party p → Sigs p π) (k : (Party p → Key) × (Party p → Key)) :
    Code p π (Sent p π × Proc p π) := do
  let s ← each p.N fun l => spread (p := p) (rows x.job M) <$> ask (.stream (k.1 l) sid x.party l)
  restOf enc x sid M o k s
variable (g : Stage) (z : Seeds p.N π) (ω : Late.Draws (kinds p π))
theorem dealAt_parts (c : Record p π) (n : ℕ) (x : Proc p π) (M : Hellos p π) (a : Sigs p π) (o : Party p → Sigs p π) (m : Mem p π)
    (l : Log p π) : dealAt g z ω enc c n x M a o m l =
      inside z (nth ω.2) (g = 3) m (logged (checkList enc c x M a o) l) >>= fun r₁ => match r₁ with
      | ((some sid, l₁), _) => drawn (sid, x.party) >>= fun k => sample (unif (Party p → Rows p Fq)) >>= fun u₀ =>
        inside z (nth ω.2) (g = 3)
          { m with streams := update m.streams (sid, x.party) (rows x.job M, vOf (rows x.job M) (listed M) x.party (ω.1.of n) u₀) }
          (logged (bodyOf enc x sid M o k) l₁) >>= fun r₂ =>
        pure (r₂.1.1.1, { m with
          streams := update m.streams (sid, x.party) (rows x.job M, vOf (rows x.job M) (listed M) x.party (ω.1.of n) u₀),
          book := r₂.2, state := { m.state with procs := m.state.procs.set n r₂.1.1.2 } }, r₂.1.2)
      | _ => pure ({}, m, l) := by
  rfl

section
variable {α β γ δ : Type}
theorem Coupled.then' {Rel : α → β → Prop} {Rel₂ : γ → δ → Prop} {a : PMF α} {b : PMF β} {f : α → PMF γ} {g : β → PMF δ}
    (c : Coupled Rel 1 0 a b) (c₂ : ∀ x y, Rel x y → Coupled Rel₂ 1 0 (f x) (g y)) : Coupled Rel₂ 1 0 (a.bind f) (b.bind g) := by
  simpa using c.bind c₂
/-- A coupling may add that both values can occur. -/
theorem Coupled.supp {Rel : α → β → Prop} {a : PMF α} {b : PMF β} (c : Coupled Rel 1 0 a b) :
    Coupled (fun x y => Rel x y ∧ x ∈ a.support ∧ y ∈ b.support) 1 0 a b := fun F F' h1 h => by
  have := c (fun x => if x ∈ a.support then F x else 0) (fun y => if y ∈ b.support then F' y else 1)
    (fun x => by split <;> simp [h1]) fun x y r => by
      by_cases hx : x ∈ a.support
      · by_cases hy : y ∈ b.support
        · simp only [if_pos hx, if_pos hy]; exact h x y ⟨r, hx, hy⟩
        · simp only [if_pos hx, if_neg hy]; exact h1 x
      · simp only [if_neg hx]; exact bot_le
  have e1 : mean a (fun x => if x ∈ a.support then F x else 0) = mean a F :=
    le_antisymm (mean_mono _ fun x hx => by simp [hx]) (mean_mono _ fun x hx => by simp [hx])
  have e2 : mean b (fun y => if y ∈ b.support then F' y else 1) = mean b F' :=
    le_antisymm (mean_mono _ fun y hy => by simp [hy]) (mean_mono _ fun y hy => by simp [hy])
  rwa [e1, e2] at this
end

/-- The table after the dealer's reads of its streams. -/
def fillS (V : Part p π) (k : Party p → Key) (sid : Digest) (j : Party p) (w : Party p → Long) : Part p π := fun a => match a with
  | .inr (.inr (.inl (.stream k' sid' j' l'))) => if k' = k l' ∧ sid' = sid ∧ j' = j then some (w l') else V _
  | a => V a
theorem fill_of' {V U : Part p π} {k : Party p → Key} {sid : Digest} {j : Party p} {w : Party p → Long}
    (h1 : ∀ l, U (PS (k l) sid j l) = some (w l)) (h2 : ∀ a, (∀ l, a ≠ PS (k l) sid j l) → U a = V a) : U = fillS V k sid j w := by
  funext a
  by_cases h : ∃ l, a = PS (k l) sid j l
  · obtain ⟨l, rfl⟩ := h
    rw [h1]; show _ = ite _ _ _; rw [if_pos ⟨rfl, rfl, rfl⟩]
  · push Not at h
    rw [h2 a h]
    unfold fillS; split
    · rename_i k' sid' j' l'
      rw [if_neg]
      rintro ⟨a1, rfl, rfl⟩; exact h l' (by rw [a1])
    · rfl
variable (z : Seeds p.N π) (ν : ℕ → Digest)
/-- The law of the dealer's reads of its streams that the table lacks. -/
theorem own_reads_eq (inlaid : Prop) (m : Mem p π) {sid : Digest} {j : Party p} (hj : j ∉ p.C) {k : (Party p → Key) × (Party p → Key)}
    (r₀ : ℕ) (b : Book p.N π) (lg : Log p π) {V : Part p π} (hK : V (KE (sid, j)) = some k) (hV : ∀ l, V (PS (k.1 l) sid j l) = none) :
    lawWith (under (ro law₂) (hostL z ν inlaid m)) (each p.N fun l => spread (p := p) r₀ <$> ask (.stream (k.1 l) sid j l)) ((b, lg), V) =
      (unif (Party p → Long)).map fun w => ((fun l => spread (p := p) r₀ (mendOf inlaid m sid j l (w l))), (b, lg), fillS V k.1 sid j w) := by
  rw [← Ladder.each_unif]
  refine Shape.eq_of_coupled (((fresh_all z ν (n := p.N) id injective_id inlaid m hj r₀ b lg hK hV)).mono ?_ le_rfl le_rfl)
  rintro ⟨v, bl, U⟩ w ⟨h1, h2, h3, h4⟩
  dsimp only at h1 h2 h3 h4
  subst h1 h2
  rw [fill_of' h3 h4]
  rfl

/-- What the dealer's process becomes. -/
def Becomes (x : Proc p π) (sid : Digest) (M : Hellos p π) (o : Party p → Sigs p π) (y : Proc p π) : Prop :=
  y.party = x.party ∧ y.batch = some ⟨sid, M, {y | (o y.1 y.2).isSome}⟩
theorem pn_restOf (x : Proc p π) (sid : Digest) (M : Hellos p π) (o : Party p → Sigs p π) (k : (Party p → Key) × (Party p → Key))
    (s : Party p → Rows p Fq) :
    Path (NoStream (p := p) (π := π)) (fun _ _ => True) (fun r => Becomes x sid M o r.2) (restOf enc x sid M o k s) := by
  unfold restOf
  refine (pn_parcels ..).bind fun wd _ => ?_
  obtain ⟨w, d⟩ := wd
  exact (pn_gamma ..).bind fun _ _ => (pn_signOn enc ..).bind fun _ _ => ⟨rfl, rfl⟩
theorem path_body (x : Proc p π) (sid : Digest) (M : Hellos p π) (o : Party p → Sigs p π) (k : (Party p → Key) × (Party p → Key)) :
    Path (fun _ => True) (fun _ _ => True) (fun r => Becomes x sid M o r.2) (bodyOf enc x sid M o k) :=
  (Path.each' fun _ => (Path.call (ans := fun _ _ => True) trivial).map fun _ _ => trivial).bind fun s _ =>
    (pn_restOf enc x sid M o k s).mono (fun _ _ => trivial) fun _ h => h
theorem pn_checkList' (c : Record p π) (x : Proc p π) (M : Hellos p π) (a : Sigs p π) (o : Party p → Sigs p π) :
    Path (NoStream (p := p) (π := π)) (fun _ _ => True) (fun r => ∀ sid, r = some sid → x.batch = none) (checkList enc c x M a o) := by
  unfold checkList
  refine (pn_vetted enc ..).bind fun _ _ => ?_
  split
  · exact fun _ e => by cases e
  · rename_i h
    exact Path.bind (mid := fun _ => True) (pn_hash _) fun _ _ => Path.bind (mid := fun _ => True) (Path.each' fun _ => pn_use _)
      fun _ _ _ _ => (not_not.1 h).1

theorem Match.congr {D D' : Digest → Party p → Prop} {st : Address p → ℕ × (Party p → Rows p Fq)} {U U' : Part p π}
    (h : Match D st U U') (e : ∀ sid i, D sid i ↔ D' sid i) : Match D' st U U' :=
  ⟨h.same, fun k sid i l hk => (h.set k sid i l hk).imp id fun h => ⟨(e _ _).1 h.1, h.2⟩, fun sid i hi hd => h.dealt sid i hi ((e _ _).2 hd)⟩
/-- The addresses dealt after process `n`, which had no batch, takes one. -/
theorem dealt_set {s : State p π} {n : ℕ} {x y : Proc p π} (hx : s.procs[n]? = some x) (hxb : x.batch = none) {sid : Digest}
    {M : Hellos p π} {o : Party p → Sigs p π} (hy : Becomes x sid M o y) (sid' : Digest) (i : Party p) :
    Dealt { s with procs := s.procs.set n y } sid' i ↔ Dealt s sid' i ∨ (sid' = sid ∧ i = x.party) := by
  have lt := (List.getElem?_eq_some_iff.1 hx).1
  constructor
  · rintro ⟨w, hw, hp, hb⟩
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
    by_cases e : k = n
    · subst e
      simp only [List.getElem_set_self] at hp hb
      rw [hy.2] at hb
      exact .inr ⟨(Option.some.inj hb).symm, hp ▸ hy.1⟩
    · refine .inl ⟨s.procs[k]'(by simpa using hk), List.getElem_mem _, ?_, ?_⟩
      · simpa [List.getElem_set_ne (Ne.symm e)] using hp
      · simpa [List.getElem_set_ne (Ne.symm e)] using hb
  · rintro (⟨w, hw, hp, hb⟩ | ⟨rfl, rfl⟩)
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
      have e : k ≠ n := fun e => by subst e; rw [List.getElem?_eq_getElem hk] at hx; cases hx; rw [hxb] at hb; cases hb
      exact ⟨s.procs[k], by simp [List.mem_iff_getElem]; exact ⟨k, by simpa using hk, List.getElem_set_ne (Ne.symm e) _⟩, hp, hb⟩
    · exact ⟨y, List.mem_iff_getElem.2 ⟨n, by simpa using lt, by simp⟩, hy.1, by rw [hy.2]; rfl⟩

section
variable {V : Part p π} {k : Party p → Key} {sid : Digest} {j : Party p} {w : Party p → Long}
theorem fillS_ps (k' : Key) (sid' : Digest) (j' l' : Party p) :
    fillS V k sid j w (PS k' sid' j' l') = if k' = k l' ∧ sid' = sid ∧ j' = j then some (w l') else V (PS k' sid' j' l') := rfl
theorem fillS_ne {e : Late.In (kinds p π) ⊕ Side p π} (he : ¬ Hid e) : fillS V k sid j w e = V e := by
  unfold fillS; split
  · exact (he ⟨_, _, _, _, rfl⟩).elim
  · rfl
end
theorem match_fill {s : State p π} {st : Address p → ℕ × (Party p → Rows p Fq)} {V V' : Part p π} (h : Match (Dealt s) st V V')
    {sid : Digest} {j : Party p} (hj : j ∉ p.C) (hnd : ¬ Dealt s sid j) {k : (Party p → Key) × (Party p → Key)}
    (hK : V' (KE (sid, j)) = some k) (r₀ : ℕ) (v : Party p → Rows p Fq) (w' : Party p → Long) :
    Match (fun sid' i => Dealt s sid' i ∨ (sid' = sid ∧ i = j)) (update st (sid, j) (r₀, v))
      (fillS V k.1 sid j fun l => inlay r₀ (v l) (w' l)) (fillS V' k.1 sid j w') := by
  refine ⟨fun e he => by rw [fillS_ne he, fillS_ne he]; exact h.same e he, fun k' sid' i l hk => ?_, fun sid' i hi hd => ?_⟩
  · rw [fillS_ps, fillS_ps] at hk
    rw [fillS_ne (nh_key _)]
    by_cases e : k' = k.1 l ∧ sid' = sid ∧ i = j
    · obtain ⟨rfl, rfl, rfl⟩ := e
      exact ⟨hj, .inr ⟨rfl, rfl⟩, k, hK, rfl⟩
    · rw [if_neg e, if_neg e] at hk
      obtain ⟨h1, h2, K, hK', h3⟩ := h.set k' sid' i l hk
      exact ⟨h1, .inl h2, K, hK', h3⟩
  · rw [fillS_ne (nh_key _)]
    by_cases e : sid' = sid ∧ i = j
    · obtain ⟨rfl, rfl⟩ := e
      refine ⟨k, hK, fun l => ⟨w' l, ?_, ?_⟩⟩
      · rw [fillS_ps, if_pos ⟨rfl, rfl, rfl⟩]
      · rw [fillS_ps, if_pos ⟨rfl, rfl, rfl⟩, update_self]
    · have hd' : Dealt s sid' i := hd.resolve_right e
      obtain ⟨K, hK', hw⟩ := h.dealt sid' i hi hd'
      have ne : (sid', i) ≠ (sid, j) := fun e' => e (Prod.mk.inj e')
      refine ⟨K, hK', fun l => ?_⟩
      obtain ⟨w₀, h1, h2⟩ := hw l
      refine ⟨w₀, ?_, ?_⟩
      · rw [fillS_ps, if_neg fun e' => e ⟨e'.2.1, e'.2.2⟩]; exact h1
      · rw [fillS_ps, if_neg fun e' => e ⟨e'.2.1, e'.2.2⟩, update_of_ne ne]; exact h2

/-- Uniform items and streams in game 2 against uniform polynomials, items and streams in game 3: the streams of game 2 are those
of game 3 with the points inlaid. -/
theorem couple_inputs (ok : p.Ok) (hr : p.rows ≤ 2 ^ 24) {r₀ : ℕ} (hr₀ : r₀ ≤ p.rows) (M : Members p) (j : Party p) :
    Coupled (fun (y : (Party p → Rows p Fq) × (Party p → Long)) (y' : (Rows p (Poly p) × (Party p → Rows p Fq)) × (Party p → Long)) =>
      y.2 = fun l => inlay r₀ (vOf r₀ M j y'.1.1 y'.1.2 l) (y'.2 l)) 1 0 (unif _) (unif _) := by
  let G (y' : (Rows p (Poly p) × (Party p → Rows p Fq)) × (Party p → Long)) : Party p → Long :=
    fun l => inlay r₀ (vOf r₀ M j y'.1.1 y'.1.2 l) (y'.2 l)
  refine Coupled.of_joint ((unif _).bind fun y' => (unif (Party p → Rows p Fq)).map fun u => ((u, G y'), y')) ?_ ?_ ?_
  · refine ext_mean fun φ => ?_
    simp only [mean_map, mean_bind]
    rw [mean_comm, mean_unif_prod]
    refine congrArg _ (funext fun u => ?_)
    rw [mean_unif_prod, mean_unif_prod]
    exact streams_uniform' ok hr r₀ hr₀ M j fun w => φ (u, w)
  · refine ext_mean fun φ => ?_
    simp only [mean_map, mean_bind, mean_const]
  · intro y hy
    obtain ⟨y', -, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
    obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
    rfl

variable (z : Seeds p.N π) (ν : ℕ → Digest)
theorem body_becomes (inlaid : Prop) (mm : Mem p π) (x : Proc p π) (sid : Digest) (M : Hellos p π) (o : Party p → Sigs p π)
    (k : (Party p → Key) × (Party p → Key)) (st : (Book p.N π × Log p π) × Part p π) :
    ∀ r ∈ (lawWith (under (ro law₂) (hostL z ν inlaid mm)) (bodyOf enc x sid M o k) st).support, Becomes x sid M o r.1.2 :=
  fun r hr => (Path.holds (Inv := fun _ => True) (fun _ _ _ _ _ _ => ⟨trivial, trivial⟩) (path_body enc x sid M o k) trivial r hr).1
/-- The rest of honest code that reads no stream, in games 2 and 3. -/
theorem rest_couples {m m' : Mem p π} (hs : m.state = m'.state) (ho : m.opened = m'.opened) {D : Digest → Party p → Prop}
    {β : Type} {post : β → Prop} {c : Code p π β} (hc : Path (NoStream (p := p) (π := π)) (fun _ _ => True) post c)
    (b : Book p.N π) (lg : Log p π) {U U' : Part p π} (h : Match D m'.streams U U') :
    Coupled (fun r r' => r.1 = r'.1 ∧ post r.1 ∧ r.2.1 = r'.2.1 ∧ Match D m'.streams r.2.2 r'.2.2) 1 0
      (lawWith (under (ro law₂) (hostL z ν False m)) c ((b, lg), U)) (lawWith (under (ro law₂) (hostL z ν True m')) c ((b, lg), U')) := by
  refine (Path.couples (Rel := fun u u' => u.1 = u'.1 ∧ Match D m'.streams u.2 u'.2)
    (fun x u u' ok hu => ?_) hc (s := ((b, lg), U)) (t := ((b, lg), U')) ⟨rfl, h⟩).mono (fun _ _ h => ⟨h.1, h.2.1, h.2.2⟩) le_rfl le_rfl
  obtain ⟨⟨b', l'⟩, V⟩ := u; obtain ⟨⟨b'', l''⟩, V'⟩ := u'
  obtain ⟨e, hV⟩ := hu
  dsimp only at e hV
  cases e
  exact (hostL_plain z ν hs ho x ok hV).mono (fun r r' h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩) le_rfl le_rfl
theorem deal_tail_eq (inlaid : Prop) (mm : Mem p π) (x : Proc p π) (hj : x.party ∉ p.C) (sid : Digest) (M : Hellos p π)
    (o : Party p → Sigs p π) {k : (Party p → Key) × (Party p → Key)} (l₁ : Log p π) {V : Part p π}
    (hK : V (KE (sid, x.party)) = some k) (hV : ∀ l, V (PS (k.1 l) sid x.party l) = none) {γ : Type}
    (F : (((Sent p π × Proc p π) × Log p π) × Book p.N π) × Part p π → γ) :
    ((lawWith (ro law₂) (inside z ν inlaid mm (logged (bodyOf enc x sid M o k) l₁)) V).bind fun r => PMF.pure (F r)) =
      (unif (Party p → Long)).bind fun w => (lawWith (under (ro law₂) (hostL z ν inlaid mm))
        (restOf enc x sid M o k fun l => spread (p := p) (rows x.job M) (mendOf inlaid mm sid x.party l (w l)))
        ((mm.book, l₁), fillS V k.1 sid x.party w)).map fun r => F (((r.1, r.2.1.2), r.2.1.1), r.2.2) := by
  rw [lawWith_inside]
  unfold bodyOf
  rw [lawWith_seq, own_reads_eq z ν inlaid mm hj _ _ _ hK hV, PMF.map_bind, PMF.bind_map, PMF.bind_bind]
  congr 1
  funext w
  simp only [Function.comp]
  rw [PMF.bind_map]
  rfl

/-- Some party has two processes at one address. -/
def Dup (t : State p π) : Prop := ∃ (n n' : ℕ) (x y : Proc p π) (a b : Batch p π), n ≠ n' ∧ t.procs[n]? = some x ∧
  t.procs[n']? = some y ∧ x.batch = some a ∧ y.batch = some b ∧ a.sid = b.sid ∧ x.party = y.party
theorem dup_of {s : State p π} {n : ℕ} {x y : Proc p π} (hx : s.procs[n]? = some x) (hxb : x.batch = none) {sid : Digest}
    {M : Hellos p π} {o : Party p → Sigs p π} (hy : Becomes x sid M o y) (hd : Dealt s sid x.party) :
    Dup { s with procs := s.procs.set n y } := by
  obtain ⟨w, hw, hp, hb⟩ := hd
  obtain ⟨k, hk⟩ := List.getElem?_of_mem hw
  obtain ⟨b, hb', e⟩ := Option.map_eq_some_iff.1 hb
  have ne : n ≠ k := fun e' => by subst e'; rw [hx] at hk; cases hk; rw [hxb] at hb'; cases hb'
  exact ⟨n, k, y, w, _, b, ne, List.getElem?_set_self (List.getElem?_eq_some_iff.1 hx).1,
    (List.getElem?_set_ne ne).trans hk, hy.2, hb', e.symm, hy.1.trans hp.symm⟩
theorem bind_pair {A B γ : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] (K : A → B → PMF γ) :
    ((unif A).bind fun a => (unif B).bind fun b => K a b) = (unif (A × B)).bind fun y => K y.1 y.2 :=
  ext_mean fun φ => by simp only [mean_bind]; rw [mean_unif_prod]
/-- Games 2 and 3 after a move: the same sent values, list, state, book and opened addresses, and matched tables. -/
structure DealAlike (r r' : (Sent p π × Mem p π × Log p π) × Part p π) : Prop where
  sent : r.1.1 = r'.1.1
  log : r.1.2.2 = r'.1.2.2
  state : r.1.2.1.state = r'.1.2.1.state
  book : r.1.2.1.book = r'.1.2.1.book
  opened : r.1.2.1.opened = r'.1.2.1.opened
  tab : Match (Dealt r.1.2.1.state) r'.1.2.1.streams r.2 r'.2
/-- A dealing from streams and a dealing from a fresh polynomial run alike, unless the address has dealt before. -/
theorem deal_couples (ok : p.Ok) (hr : p.rows ≤ 2 ^ 24) (ω₁ : Coins p) (ω₂ : Fin p.procs → Digest) {m m' : Mem p π} (l : Log p π)
    {U U' : Part p π} (hs : m.state = m'.state) (ho : m.opened = m'.opened) (hb : m.book = m'.book)
    (h : Match (Dealt m.state) m'.streams U U') (c₀ : Record p π) {n : ℕ} {x : Proc p π} (hx : m.state.procs[n]? = some x)
    (hC : x.party ∉ p.C) (hn : n < p.procs) (M : Hellos p π) (a : Sigs p π) (o : Party p → Sigs p π) :
    Coupled (fun r r' => DealAlike r r' ∨ Dup r.1.2.1.state) 1 0 (lawWith (ro law₂) (dealAt 2 z (ω₁, ω₂) enc c₀ n x M a o m l) U)
      ((unif (Rows p (Poly p))).bind fun c => lawWith (ro law₂) (dealAt 3 z ((fun _ => c), ω₂) enc c₀ n x M a o m' l) U') := by
  have ofc (c : Rows p (Poly p)) : Coins.of (p := p) (fun _ => c) n = c := by simp [Coins.of, nth, hn]
  simp only [dealAt_parts, ofc, show ((2 : Stage) = 3) = False from eq_false (by decide), show ((3 : Stage) = 3) = True from eq_true rfl]
  simp only [lawWith_seq]
  rw [PMF.bind_comm (unif (Rows p (Poly p)))]
  refine Coupled.then' (inside_plain z _ hs ho hb (pn_checkList' enc ..) l h) ?_
  rintro ⟨⟨⟨res, l₁⟩, bk⟩, V⟩ ⟨_, V'⟩ ⟨rfl, hpost, hV⟩
  cases res with
  | none =>
    simp only [lawWith_pure, PMF.bind_const]
    exact Coupled.pure (.inl ⟨rfl, rfl, hs, hb, ho, hV⟩)
  | some sid =>
  have hxb : x.batch = none := hpost sid rfl
  dsimp only at hV ⊢
  simp only [lawWith_seq, lawWith_sample, PMF.bind_map, lawWith_pure, Function.comp_def]
  rw [PMF.bind_comm (unif (Rows p (Poly p)))]
  refine Coupled.then' (Coupled.supp (match_runs (c := drawn (sid, x.party)) (open_call (nh_key (sid, x.party))) hV)) ?_
  rintro ⟨k, V₁⟩ ⟨_, V₁'⟩ ⟨⟨rfl, hV₁⟩, -, hs2⟩
  have hK' : V₁' (KE (sid, x.party)) = some k := by
    rw [drawn, side, lawWith_call] at hs2
    have := congrFun (mem_ro law₂ hs2).1 (KE (sid, x.party))
    simpa using this
  have hK : V₁ (KE (sid, x.party)) = some k := (hV₁.same _ (nh_key _)).trans hK'
  dsimp only at hV₁ ⊢
  by_cases hd : Dealt m.state sid x.party
  · refine Coupled.of_left _ fun r hr _ => .inr ?_
    obtain ⟨u₀, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    obtain ⟨r₂, hr₂, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    rw [(PMF.mem_support_pure_iff ..).1 hr]
    rw [lawWith_inside] at hr₂
    obtain ⟨r₃, hr₃, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr₂
    exact dup_of hx hxb (body_becomes enc z _ _ _ x sid M o k _ r₃ hr₃) hd
  have free (W W' : Part p π) (hW : Match (Dealt m.state) m'.streams W W') (l : Party p) :
      W (PS (k.1 l) sid x.party l) = none ∧ W' (PS (k.1 l) sid x.party l) = none :=
    ⟨Option.not_isSome_iff_eq_none.1 fun e => hd (hW.set _ _ _ _ (.inr e)).2.1,
      Option.not_isSome_iff_eq_none.1 fun e => hd (hW.set _ _ _ _ (.inl e)).2.1⟩
  simp only [deal_tail_eq enc z _ _ _ x hC sid M o l₁ hK fun l => (free _ _ hV₁ l).1,
    deal_tail_eq enc z _ _ _ x hC sid M o l₁ hK' fun l => (free _ _ hV₁ l).2]
  rw [bind_pair, bind_pair (A := Rows p (Poly p)), bind_pair (A := Rows p (Poly p) × (Party p → Rows p Fq))]
  refine Coupled.then' (couple_inputs ok hr (r₀ := rows x.job M) (min_le_left _ _) (listed M) x.party) ?_
  rintro ⟨u₀, w⟩ ⟨⟨c, u⟩, w'⟩ e
  dsimp only at e ⊢
  subst e
  have vals : (fun l => spread (p := p) (rows x.job M) (mendOf True { m' with
        streams := update m'.streams (sid, x.party) (rows x.job M, vOf (rows x.job M) (listed M) x.party c u) } sid x.party l (w' l))) =
      fun l => spread (p := p) (rows x.job M) (inlay (rows x.job M) (vOf (rows x.job M) (listed M) x.party c u l) (w' l)) := by
    funext l; simp only [mendOf, if_true, update_self]
  rw [vals]
  simp only [mendOf, if_false, id]
  conv => enter [5, 2, 3, 1, 1]; rw [← hb]
  have key := rest_couples z (nth ω₂)
    (m := { m with streams := update m.streams (sid, x.party) (rows x.job M, vOf (rows x.job M) (listed M) x.party (ω₁.of n) u₀) })
    (m' := { m' with streams := update m'.streams (sid, x.party) (rows x.job M, vOf (rows x.job M) (listed M) x.party c u) }) hs ho
    (pn_restOf enc x sid M o k fun l => spread (p := p) (rows x.job M)
      (inlay (rows x.job M) (vOf (rows x.job M) (listed M) x.party c u l) (w' l))) m.book l₁
    (match_fill hV₁ hC hd hK' (rows x.job M) (vOf (rows x.job M) (listed M) x.party c u) w')
  refine Coupled.map (key.mono ?_ le_rfl le_rfl)
  rintro ⟨⟨o₁, y⟩, ⟨b₁, l₂⟩, W⟩ ⟨_, ⟨_, _⟩, W'⟩ ⟨rfl, hy, ⟨⟩, hW⟩
  exact .inl ⟨rfl, rfl, by dsimp only; rw [hs], rfl, ho, hW.congr fun sid' i => (dealt_set hx hxb hy sid' i).symm⟩
end Gyre.Keyed.Typed.Lifted
