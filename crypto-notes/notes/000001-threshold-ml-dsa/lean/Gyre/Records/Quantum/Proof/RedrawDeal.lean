import Gyre.Records.Quantum.Proof.RedrawFresh
/-! # A dealing in games 2 and 3 -/
noncomputable section
namespace Gyre.Records.Typed.Lifted.Redraw
open Common Gyre.Circuit Classical Finset Function
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open Gyre.Keyed.Typed.Lifted (block inlay)
open Gyre.Engine (Valid)
open scoped BigOperators ENNReal
variable {p : Setup} {π : Primitives}
variable (enc : Use × Digest → Bytes)

/-- What the dealer does after it reads its streams. -/
def restOf (x : Proc p π) (sid : Digest) (M : Hellos p π) (o : Party p → Sigs p π) (links : Party p → Option (π.kem.CT × Key))
    (k : (Party p → Key) × (Party p → Key)) (s : Party p → Rows p Fq) : Code p π (Sent p π × Proc p π) := do
  let j := x.party; let r := x.duty.rows M; let c := x.duty.who.com
  let q : Rows p (Poly p) := fun t => through c (listed M) j (s · t)
  let (w, d) ← parcels x sid M o links k fun l t => c.at (q t) l - s l t
  let h : Head p := ⟨d, values c (listed M) j (header r q (← gamma sid (x.num j) d)).sigma⟩
  let σ ← signOn enc j .header (.head sid (x.num j) (h.lines c))
  pure (({ head := some (h, w), sigs := fun _ => σ } : Sent p π), ({ x with
    batch := some ⟨sid, M, {y | (o y.1 y.2).isSome}⟩, out := k.1, coins := k.2, own := some (h, w), mine := fun t => c.at (q t) j } : Proc p π))
/-- The dealer's reads of its streams, and the rest. -/
def bodyOf (x : Proc p π) (sid : Digest) (M : Hellos p π) (o : Party p → Sigs p π) (links : Party p → Option (π.kem.CT × Key))
    (k : (Party p → Key) × (Party p → Key)) : Code p π (Sent p π × Proc p π) := do
  let s ← each p.N fun l => if (M l).isSome then spread (p := p) (x.duty.rows M) <$> ask (.stream (k.1 l) sid (x.num x.party) (x.num l)) else pure 0
  restOf enc x sid M o links k s
/-- The memory of a dealing with the polynomials `c` and the items `u`. -/
def dealing (c : Rows p (Poly p)) (x : Proc p π) (M : Hellos p π) (m : Mem p π) (sid : Digest) (u : Party p → Rows p Fq) : Mem p π :=
  m.deals x sid M (vOf (x.duty.rows M) x.duty.who.com (listed M) x.party c u)
variable (z : Seeds p.N π) (ν : ℕ → Digest)
/-- A dealing after its checks. -/
def dealTail (inlaid : Prop) (c : Rows p (Poly p)) (n : ℕ) (x : Proc p π) (M : Hellos p π) (o : Party p → Sigs p π) (m : Mem p π) (sid : Digest)
    (links : Party p → Option (π.kem.CT × Key)) (l : Log p π) : Tabs p π (Sent p π × Mem p π × Log p π) :=
  keysAt x sid M >>= fun k => sample (unif (Party p → Rows p Fq)) >>= fun u =>
    inside z ν inlaid (dealing c x M m sid u) (logged (bodyOf enc x sid M o links k) l) >>= fun r =>
    pure (r.1.1.1, { dealing c x M m sid u with book := r.2, state := { m.state with procs := m.state.procs.set n r.1.1.2 } }, r.1.2)
theorem dealAt_tail (g : Stage) (ω : Late.Draws (kinds p π)) (n : ℕ) (x : Proc p π) (M : Hellos p π) (a : Sigs p π) (o : Party p → Sigs p π)
    (m : Mem p π) (l : Log p π) :
    dealAt g z ω enc n x M a o m l = inside z (nth ω.2) (g = 3) m (logged (checkList enc m.state.seeds x M a o) l) >>= fun r =>
      r.1.1.elim (pure ({}, { m with book := r.2 }, r.1.2)) fun y =>
        dealTail enc z (nth ω.2) (g = 3) (ω.1.of n) n x M o { m with book := r.2 } y.1 y.2 r.1.2 := by
  unfold dealAt; dsimp only; congr 1; funext ⟨⟨res, l₁⟩, b⟩
  rcases res with _ | ⟨sid, links⟩ <;> rfl

section
variable {c : Committee p} {M : Hellos p π} {β : Type}
theorem list_some {v : Party p → β} {k a} (h : byList c M v k = some a) : ∃ j, (M j).isSome ∧ num c j = k := by
  obtain ⟨j, hj, -⟩ := Option.map_eq_some_iff.1 h
  exact ⟨j, by simpa using List.find?_some hj⟩
theorem num_eq (ok : c.Ok) {i j} (hi : i ∈ c.members) (hj : j ∈ c.members) (e : num c i = num c j) : i = j :=
  ok.2.2.2.2.1 hi hj (ZMod.val_injective _ e)
theorem list_num (ok : c.Ok) (hM : ∀ l, (M l).isSome → l ∈ c.members) (v : Party p → β) {l} (hl : (M l).isSome) :
    byList c M v (num c l) = some (v l) := by
  unfold byList
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 ((List.find?_isSome (p := fun j => decide ((M j).isSome ∧ num c j = num c l))).2
    ⟨l, List.mem_finRange l, decide_eq_true ⟨hl, rfl⟩⟩)
  have : (M j).isSome ∧ num c j = num c l := by simpa using List.find?_some hj
  rw [hj, num_eq ok (hM _ this.1) (hM _ hl) this.2]; rfl
end
/-- The table after the dealer's reads of its streams. -/
def fillS (V : Part p π) (K : Fin (p.T + 1) → Key) (sid : Digest) (j : ℕ) (w : ℕ → Option Long) : Part p π := fun a => match a with
  | .inr (.inr (.inl (.stream k' sid' j' l'))) => if k' = nth K l' ∧ sid' = sid ∧ j' = j ∧ (w l').isSome then w l' else V _
  | a => V a
section
variable {V : Part p π} {K : Fin (p.T + 1) → Key} {sid : Digest} {j : ℕ} {w : ℕ → Option Long}
theorem fillS_ps (k' : Key) (sid' : Digest) (j' l' : ℕ) : fillS V K sid j w (PS k' sid' j' l') =
    if k' = nth K l' ∧ sid' = sid ∧ j' = j ∧ (w l').isSome then w l' else V (PS k' sid' j' l') := rfl
theorem fillS_ne {e : Late.In (kinds p π) ⊕ Side p π} (he : ∀ k sid i l, e ≠ PS k sid i l) : fillS V K sid j w e = V e := by
  unfold fillS; split
  · exact (he _ _ _ _ rfl).elim
  · rfl
end
/-- What a dealing needs of its list. -/
structure Lists (x : Proc p π) (M : Hellos p π) : Prop where
  ok : x.duty.who.com.Ok
  within : ∀ l, (M l).isSome → l ∈ x.duty.who.com.members
  le : ∀ l, (M l).isSome → x.num l ≤ p.T
variable {x : Proc p π} {M : Hellos p π}
/-- The law of the dealer's reads of its streams that the table lacks. -/
theorem own_reads_eq (L : Lists x M) (inlaid : Prop) (m : Mem p π) {sid : Digest} {j : ℕ} (hj : m.Dealt sid j) {K : Fin (p.T + 1) → Key}
    {k : Party p → Key} (hk : ∀ l, (M l).isSome → k l = nth K (x.num l)) (r₀ : ℕ) (s : Book p.N π × Log p π) {V : Part p π}
    (hK : V (KE (sid, j)) = some K) (hV : ∀ k l, V (PS k sid j l) = none) :
    lawWith (under (ro law₂) (hostL z ν inlaid m))
      (each p.N fun l => if (M l).isSome then spread (p := p) r₀ <$> ask (.stream (k l) sid j (x.num l)) else pure 0) (s, V) =
      (unif (Party p → Long)).map fun w => ((fun l => if (M l).isSome then spread (p := p) r₀ (mendOf inlaid m sid j (x.num l) (w l)) else 0), s,
        fillS V K sid j (byList x.duty.who.com M w)) := by
  have : (fun l => if (M l).isSome then spread (p := p) r₀ <$> ask (p := p) (π := π) (.stream (k l) sid j (x.num l)) else pure 0) =
      fun l => if (M l).isSome then spread (p := p) r₀ <$> ask (p := p) (π := π) (.stream (nth K (x.num l)) sid j (x.num l)) else pure 0 := by
    funext l; split
    · rw [hk l ‹_›]
    · rfl
  rw [← Ladder.each_unif, this]
  refine Keyed.Shape.eq_of_coupled ((fresh_all z ν (fun l => (M l).isSome) x.num
    (fun i i' a b => num_eq L.ok (L.within i a) (L.within i' b)) L.le inlaid m hj r₀ s hK fun _ _ => hV ..).mono ?_ le_rfl le_rfl)
  rintro ⟨v, bl, U⟩ w ⟨h1, h2, h3, h4⟩
  dsimp only at h1 h2 h3 h4
  subst h1 h2
  refine Prod.ext rfl (Prod.ext rfl (funext fun a => ?_))
  by_cases h : ∃ l, (M l).isSome ∧ a = PS (nth K (x.num l)) sid j (x.num l)
  · obtain ⟨l, hl, rfl⟩ := h
    have e : byList x.duty.who.com M w (x.num l) = some (w l) := list_num L.ok L.within w hl
    dsimp only
    rw [h3 l hl, fillS_ps, e, if_pos ⟨rfl, rfl, rfl, rfl⟩]
  · dsimp only
    rw [h4 a fun i hi e => h ⟨i, hi, e⟩]
    unfold fillS; split
    · rw [if_neg]
      rintro ⟨rfl, rfl, rfl, e⟩
      obtain ⟨_, e⟩ := Option.isSome_iff_exists.1 e
      obtain ⟨l, hl, rfl⟩ := list_some e
      exact h ⟨l, hl, rfl⟩
    · rfl

/-- What the dealer's process becomes. -/
def Becomes (x : Proc p π) (sid : Digest) (y : Proc p π) : Prop :=
  y.party = x.party ∧ y.duty = x.duty ∧ y.batch.map (·.sid) = some sid
theorem pq_restOf (x : Proc p π) (sid : Digest) (M : Hellos p π) (o : Party p → Sigs p π) (links) (k : (Party p → Key) × (Party p → Key))
    (s : Party p → Rows p Fq) : PathQ (fun r => Becomes x sid r.2) (restOf enc x sid M o links k s) := by
  unfold restOf
  refine (pq_parcels ..).bind fun wd _ => ?_
  obtain ⟨w, d⟩ := wd
  exact (pq_gamma ..).bind fun _ _ => (pq_signOn ..).bind fun _ _ => ⟨rfl, rfl, rfl⟩
theorem pq_body (x : Proc p π) (sid : Digest) (M : Hellos p π) (o : Party p → Sigs p π) (links) (k : (Party p → Key) × (Party p → Key)) :
    PathQ (fun r => Becomes x sid r.2) (bodyOf enc x sid M o links k) :=
  (Path.each' fun _ => path_ite (fun _ => (pq_ask (by trivial)).map fun _ _ => by trivial) fun _ => by trivial).bind fun s _ =>
    pq_restOf enc x sid M o links k s

theorem match_fill (L : Lists x M) {m : Mem p π} {V V' : Part p π} (h : Matches m V V') {sid : Digest} (hnd : ¬ m.Dealt sid (x.num x.party))
    {K : Fin (p.T + 1) → Key} (hK : V' (KE (sid, x.num x.party)) = some K) (v : Party p → Rows p Fq) (w' : Party p → Long) :
    Matches (m.deals x sid M v) (fillS V K sid (x.num x.party) (byList x.duty.who.com M fun l => inlay (x.duty.rows M) (v l) (w' l)))
      (fillS V' K sid (x.num x.party) (byList x.duty.who.com M w')) := by
  have D (a : Address) : DealtAt (m.deals x sid M v) a ↔ a = (sid, x.num x.party) ∨ DealtAt m a := by
    simp [DealtAt, Mem.Dealt, Mem.deals, eq_comm]
  have st : (m.deals x sid M v).streams = update m.streams (sid, x.num x.party) (x.duty.rows M, byList x.duty.who.com M v) := rfl
  have nk (a : Address) : fillS V' K sid (x.num x.party) (byList x.duty.who.com M w') (KE a) = V' (KE a) := rfl
  refine ⟨fun e he => ?_, fun k' sid' i l hk => ?_, fun k' sid' i l => ?_, fun sid' i l hd hl => ?_, h.give⟩
  · rw [fillS_ne fun _ _ _ _ c => he ⟨_, c, trivial⟩, fillS_ne fun _ _ _ _ c => he ⟨_, c, trivial⟩]; exact h.same e he
  · rw [D, not_or] at hk
    rw [fillS_ps, if_neg fun c => hk.1 (Prod.ext c.2.1 c.2.2.1)]; exact h.free _ _ _ _ hk.2
  · rw [fillS_ps, fillS_ps, st]
    by_cases e : (sid', i) = (sid, x.num x.party)
    · cases e
      have f := h.free k' sid (x.num x.party) l hnd
      have f' := h.stream k' sid (x.num x.party) l
      rw [f] at f'
      rw [update_self, f, f']
      cases c : byList x.duty.who.com M w' l with
      | none =>
        have : byList x.duty.who.com M (fun l => inlay (x.duty.rows M) (v l) (w' l)) l = none := by
          unfold byList at c ⊢; simpa using c
        simp [this]
      | some w =>
        obtain ⟨j, hj, rfl⟩ := list_some c
        rw [list_num L.ok L.within _ hj] at c ⊢
        cases c
        by_cases ek : k' = nth K (num x.duty.who.com j)
        · simp [ek, mendS, list_num L.ok L.within _ hj]
        · simp [ek]
    · rw [update_of_ne e, if_neg fun c => e (Prod.ext c.2.1 c.2.2.1), if_neg fun c => e (Prod.ext c.2.1 c.2.2.1)]; exact h.stream ..
  · rw [nk]
    by_cases e : (sid', i) = (sid, x.num x.party)
    · cases e
      rw [st, update_self] at hl
      obtain ⟨_, c⟩ := Option.isSome_iff_exists.1 hl
      obtain ⟨j, hj, rfl⟩ := list_some c
      exact ⟨K, hK, by rw [fillS_ps, list_num L.ok L.within _ hj]; simp⟩
    · rw [st, update_of_ne e] at hl
      obtain ⟨K', hK', hw⟩ := h.full sid' i l (((D _).1 hd).resolve_left e) hl
      exact ⟨K', hK', by rw [fillS_ps, if_neg fun c => e (Prod.ext c.2.1 c.2.2.1)]; exact hw⟩

theorem deal_tail_eq (L : Lists x M) (inlaid : Prop) (mm : Mem p π) {sid : Digest} (hj : mm.Dealt sid (x.num x.party))
    (o : Party p → Sigs p π) (links) {K : Fin (p.T + 1) → Key} {k : (Party p → Key) × (Party p → Key)}
    (hk : ∀ l, (M l).isSome → k.1 l = nth K (x.num l)) (l₁ : Log p π) {V : Part p π}
    (hK : V (KE (sid, x.num x.party)) = some K) (hV : ∀ k l, V (PS k sid (x.num x.party) l) = none) {γ : Type}
    (F : (((Sent p π × Proc p π) × Log p π) × Book p.N π) × Part p π → γ) :
    ((lawWith (ro law₂) (inside z ν inlaid mm (logged (bodyOf enc x sid M o links k) l₁)) V).bind fun r => PMF.pure (F r)) =
      (unif (Party p → Long)).bind fun w => (lawWith (under (ro law₂) (hostL z ν inlaid mm))
        (restOf enc x sid M o links k fun l =>
          if (M l).isSome then spread (p := p) (x.duty.rows M) (mendOf inlaid mm sid (x.num x.party) (x.num l) (w l)) else 0)
        ((mm.book, l₁), fillS V K sid (x.num x.party) (byList x.duty.who.com M w))).map fun r => F (((r.1, r.2.1.2), r.2.1.1), r.2.2) := by
  rw [lawWith_inside]
  unfold bodyOf
  rw [lawWith_seq, own_reads_eq z ν L inlaid mm hj hk _ _ hK hV, PMF.map_bind, PMF.bind_map, PMF.bind_bind]
  congr 1
  funext w
  simp only [Function.comp]
  rw [PMF.bind_map]
  rfl
theorem open_keysAt (x : Proc p π) (sid : Digest) (M : Hellos p π) : Open (keysAt x sid M) :=
  (open_drawn _).bind fun _ _ => (Path.sample _).bind fun ⟨_, _⟩ _ => trivial
theorem keysAt_sets (x : Proc p π) (sid : Digest) (M : Hellos p π) (U : Part p π) : ∀ r ∈ (lawWith (ro law₂) (keysAt x sid M) U).support,
    ∃ K, r.2 (KE (sid, x.num x.party)) = some K ∧ ∀ l, (M l).isSome → r.1.1 l = nth K (x.num l) := by
  intro r hr
  obtain ⟨k, hk, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨K, hK, e⟩ := drawn_sets _ _ k hk
  simp only [lawWith_seq, lawWith_sample, PMF.bind_map, lawWith_pure, Function.comp_def] at hr
  obtain ⟨⟨s, c⟩, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
  rw [(PMF.mem_support_pure_iff ..).1 hr]
  exact ⟨K, hK, fun l hl => by dsimp only; rw [if_pos hl, e]⟩
theorem bind_pair {A B γ : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] (K : A → B → PMF γ) :
    ((unif A).bind fun a => (unif B).bind fun b => K a b) = (unif (A × B)).bind fun y => K y.1 y.2 :=
  ext_mean fun φ => by simp only [mean_bind]; rw [mean_unif_prod]
/-- The memories of games 2 and 3 agree but for the streams. -/
structure Alike (m m' : Mem p π) : Prop where
  state : m.state = m'.state
  book : m.book = m'.book
  dealt : m.dealt = m'.dealt
  opened : m.opened = m'.opened
  gifts : m.gifts = m'.gifts
/-- Games 2 and 3 after a move: the same sent values and list, alike memories, and matched tables. -/
structure DealAlike (r r' : (Sent p π × Mem p π × Log p π) × Part p π) : Prop where
  sent : r.1.1 = r'.1.1
  log : r.1.2.2 = r'.1.2.2
  mem : Alike r.1.2.1 r'.1.2.1
  tab : Matches r'.1.2.1 r.2 r'.2
/-- A dealing from streams and a dealing from a fresh polynomial run alike, at an address that has not dealt before. -/
theorem tail_couples (hr : p.rows ≤ 2 ^ 24) (L : Lists x M) (c₀ : Rows p (Poly p)) {m m' : Mem p π} (l : Log p π) {U U' : Part p π} (A : Alike m m')
    (h : Matches m' U U') (n : ℕ) (o : Party p → Sigs p π) {sid : Digest} (hd : ¬ m'.Dealt sid (x.num x.party)) (links) :
    Coupled DealAlike 1 0 (lawWith (ro law₂) (dealTail enc z ν False c₀ n x M o m sid links l) U)
      ((unif (Rows p (Poly p))).bind fun c => lawWith (ro law₂) (dealTail enc z ν True c n x M o m' sid links l) U') := by
  simp only [dealTail, lawWith_seq, lawWith_sample, PMF.bind_map, lawWith_pure, Function.comp_def]
  rw [PMF.bind_comm (unif (Rows p (Poly p)))]
  refine Coupled.then' (Coupled.supp (match_runs (open_keysAt x sid M) h)) ?_
  rintro ⟨k, V₁⟩ ⟨_, V₁'⟩ ⟨⟨rfl, hV₁⟩, -, hs2⟩
  obtain ⟨K, hK', hk⟩ := keysAt_sets _ _ _ _ _ hs2
  dsimp only at hV₁ hK' hk ⊢
  have hK : V₁ (KE (sid, x.num x.party)) = some K := (hV₁.same _ (nh_key _)).trans hK'
  have free' (k l) : V₁' (PS k sid (x.num x.party) l) = none := hV₁.free _ _ _ _ hd
  have free (k l) : V₁ (PS k sid (x.num x.party) l) = none := by rw [hV₁.stream, free']; rfl
  have own (c m u) : (dealing c x M m sid u).Dealt sid (x.num x.party) := ⟨_, List.mem_cons_self, rfl⟩
  simp only [deal_tail_eq enc z ν L _ _ (own ..) o links hk l hK free, deal_tail_eq enc z ν L _ _ (own ..) o links hk l hK' free']
  rw [bind_pair, bind_pair (A := Rows p (Poly p)), bind_pair (A := Rows p (Poly p) × (Party p → Rows p Fq))]
  refine Coupled.then' (couple_inputs hr (r₀ := x.duty.rows M) (min_le_left _ _) L.ok (M := listed M)
    (fun i hi => L.within i (by simpa [listed] using hi)) x.party) ?_
  rintro ⟨u₀, w⟩ ⟨⟨c, u⟩, w'⟩ e
  dsimp only at e ⊢
  subst e
  have vals : (fun l => if (M l).isSome then spread (p := p) (x.duty.rows M)
        (mendOf True (dealing c x M m' sid u) sid (x.num x.party) (x.num l) (w' l)) else 0) =
      fun l => if (M l).isSome then spread (p := p) (x.duty.rows M)
        (inlay (x.duty.rows M) (vOf (x.duty.rows M) x.duty.who.com (listed M) x.party c u l) (w' l)) else 0 := by
    funext l; split
    · next hl => simp only [mendOf, if_true, dealing, Mem.deals, update_self, mendS, Proc.num, list_num L.ok L.within _ hl, Option.elim_some]
    · rfl
  rw [vals]
  simp only [mendOf, if_false, id]
  rw [show (dealing c x M m' sid u).book = (dealing c₀ x M m sid u₀).book from A.book.symm]
  refine Coupled.map (((run_couples z ν (m := dealing c₀ x M m sid u₀) (m' := dealing c x M m' sid u) (by simp only [dealing, Mem.deals, A.dealt])
    A.opened _ _ (match_fill L hV₁ hd hK' _ w'))).mono ?_ le_rfl le_rfl)
  rintro ⟨⟨o₁, y⟩, ⟨b₁, l₂⟩, W⟩ ⟨_, ⟨_, _⟩, W'⟩ ⟨rfl, ⟨⟩, hW⟩
  exact ⟨rfl, rfl, ⟨by dsimp only; rw [A.state], rfl, by simp only [dealing, Mem.deals, A.dealt], A.opened, A.gifts⟩, hW⟩
end Gyre.Records.Typed.Lifted.Redraw
