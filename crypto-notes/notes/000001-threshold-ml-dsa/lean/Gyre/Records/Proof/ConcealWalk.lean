import Gyre.Records.Proof.ConcealReads
/-! # Shifting hidden keys: the code of one process -/
noncomputable section
namespace Gyre.Records
open Common Gyre.Circuit Classical Function
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Suite Note Ext header Coins gyre)
open Gyre.Reshare (Committee Name Task Sid HashIn PadIn Ask Bounded luck rowsOf dealt program slice)
open Gyre.Keyed (Key closed Digest Long spread start inlay)
variable {p : Setup} {π : Primitives} {α β : Type} {δ : Shift p π} {z : Seeds p.N π} {keys : ℕ → Party p → Key}
  {m m' : Mem p π} {P : Pocket p π → Prop} {enc : Text p π → Bytes}

def Shift.at (δ : Shift p π) (sid : Batch p π) (x : Proc p π) : Proc p π :=
  { x with out := fun l => x.out l + δ.D sid x.party l, keys := fun i => (x.keys i).map (· + δ.D sid i x.party) }
/-- What the walk needs of a process that has dealt in `sid`. -/
structure Fit (δ : Shift p π) (z : Seeds p.N π) (keys : ℕ → Party p → Key) (sid : Batch p π) (x : Proc p π) : Prop where
  honest : x.party ∉ p.C
  own : ∀ l, drawn keys sid x.party l = some (x.out l)
  taken : ∀ i, ∀ k ∈ x.keys i, Sim₂.Legit keys k sid i x.party
  script : ∀ V ∈ x.script, ∀ i ∈ V.D, (x.keys i).isSome ∨ i = x.party
  objected : ∀ i ∈ x.objected, i ∈ p.C
  halves : ∀ i l, i ∈ p.C ∨ l ∈ p.C → δ.dh sid i l = 0
  tags : ∀ i l, i ∈ p.C → δ.dt sid i l = 0
  apart : z.Apart
  slot : (z.kem x.slot).1 = sid.1.record.keys x.party
namespace Sim₂
local notation "S" => Sim₂ δ z keys m m'
theorem some_of {ι : Type} {P' : ι → Pocket p π → Prop} {c : Code p π α} {c' : Code p π β} {Q} (h : ∀ t, P t → ∃ i, P' i t)
    (k : ∀ i, S (P' i) c c' Q) : S P c c' Q := fun t t' n a => let ⟨i, b⟩ := h t a; k i t t' n b
theorem know {A : Prop} {c : Code p π α} {c' : Code p π β} {Q} (k : A → S P c c' Q) : S (fun t => A ∧ P t) c c' Q :=
  fun t t' n a => k a.1 t t' n a.2
theorem ite' {c c' : Prop} [Decidable c] [Decidable c'] {a a' : Code p π α} {b b' : Code p π β} {Q} (e : c ↔ c')
    (ha : c → S P a b Q) (hb : ¬ c → S P a' b' Q) : S P (if c then a else a') (if c' then b else b') Q := by
  by_cases h : c
  · rw [if_pos h, if_pos (e.1 h)]; exact ha h
  · rw [if_neg h, if_neg (mt e.2 h)]; exact hb h
theorem eachAny {n : ℕ} {f f' : Fin n → Code p π α} (h : ∀ i, S (fun _ => True) (f i) (f' i) Eq) : S P (Common.each n f) (Common.each n f') Eq :=
  (each (fun _ _ _ _ _ _ => trivial) h).mono (fun _ _ => trivial) fun _ _ => funext
theorem foldlM {f f' : α → β → Code p π α} (l : List β) (h : ∀ a, ∀ b ∈ l, S (fun _ => True) (f a b) (f' a b) Eq) (a : α) :
    S P (l.foldlM f a) (l.foldlM f' a) Eq := by
  induction l generalizing a P with
  | nil => exact pure rfl
  | cons b l ih =>
    rw [List.foldlM_cons, List.foldlM_cons]
    exact ((h a b (.head _)).mono (fun _ _ => trivial) fun _ _ => id).any fun _ _ e => e ▸ ih (fun a b hb => h a b (.tail _ hb)) _
theorem mapM {f f' : β → Code p π α} (l : List β) (h : ∀ b ∈ l, S (fun _ => True) (f b) (f' b) Eq) : S P (l.mapM f) (l.mapM f') Eq := by
  induction l generalizing P with
  | nil => exact pure rfl
  | cons b l ih =>
    rw [List.mapM_cons, List.mapM_cons]
    exact ((h b (.head _)).mono (fun _ _ => trivial) fun _ _ => id).any fun _ _ e => (ih fun b hb => h b (.tail _ hb)).any fun _ _ e' => pure (by rw [e, e'])
variable {sid : Batch p π} {x : Proc p π}
theorem tagsOn (f : Fit δ z keys sid x) (y) : S P (tagsOn x sid y) (tagsOn (δ.at sid x) sid y) Eq := eachAny fun l => by
  simp only [Shift.at]
  cases h : x.keys l with
  | none => exact pure rfl
  | some k => exact tag (f.taken l k h) (f.tags _ _)
theorem valid (f : Fit δ z keys sid x) (y τ) : S P (valid enc x sid y τ) (valid enc (δ.at sid x) sid y τ) Eq := by
  refine map (eachAny fun i => ?_) fun _ _ e => by rw [e]
  rcases τ i with _ | a | s
  · exact pure rfl
  · exact tag (.inr (f.own i)) (f.tags _ _)
  · exact signedBy
theorem part_one (f : Fit δ z keys sid x) {V G v i k} (hn : i ≠ x.party) (hk : x.keys i = some k) (g : Long → α) : S P
    (Records.ask (.half (x.out i) sid x.party i) >>= fun (u : Key) => Records.ask (.half k sid i x.party) >>= fun (w : Key) =>
      Records.ask (.pad (u + w) sid V G v (min i x.party) (max i x.party)) >>= fun y => Pure.pure (g y))
    (Records.ask (.half (x.out i + δ.D sid x.party i) sid x.party i) >>= fun (u : Key) =>
      Records.ask (.half (k + δ.D sid i x.party) sid i x.party) >>= fun (w : Key) =>
      Records.ask (.pad (u + w) sid V G v (min i x.party) (max i x.party)) >>= fun y => Pure.pure (g y)) Eq := by
  refine (half (.inr (f.own i)) fun h => f.halves _ _ (.inl h)).bind (P' := fun u t => t.2 (.inr (.half (x.out i) sid x.party i)) = some u)
    (fun _ _ _ _ r => runs_half (f.own i) r) fun u _ e => ?_
  subst e
  refine (half (f.taken i k hk) fun h => f.halves _ _ (.inl h)).bind (P' := fun w t => t.2 (.inr (.half (x.out i) sid x.party i)) = some u ∧
    (i ∉ p.C → t.2 (.inr (.half k sid i x.party)) = some w))
    (fun _ _ _ h r => ⟨runs_grows r h, fun hi => runs_half ((f.taken i k hk).resolve_left hi) r⟩) fun w _ e => ?_
  subst e
  refine any (Q := Eq) ?_ fun _ _ e => pure (by rw [e])
  by_cases hc : i ∈ p.C
  · rw [f.halves _ _ (.inl hc), f.halves _ _ (.inr hc), add_zero, add_zero]
    refine pad_open ?_
    rcases le_total i x.party with h | h <;> simp [h, hc]
  have hd := (f.taken i k hk).resolve_left hc
  rcases le_total i x.party with h | h
  · rw [min_eq_left h, max_eq_right h, add_comm (G := Key) u w, show (u + δ.dh sid x.party i + (w + δ.dh sid i x.party) : Key) =
      w + u + δ.dh sid i x.party + δ.dh sid x.party i by abel]
    exact (pad_pair hn hd (f.own i)).mono (fun _ h => ⟨h.2 hc, h.1⟩) fun _ _ => id
  · rw [min_eq_right h, max_eq_left h, show (u + δ.dh sid x.party i + (w + δ.dh sid i x.party) : Key) =
      u + w + δ.dh sid x.party i + δ.dh sid i x.party by abel]
    exact (pad_pair hn.symm (f.own i) hd).mono (fun _ h => ⟨h.1, h.2 hc⟩) fun _ _ => id
theorem part (f : Fit δ z keys sid x) {V G v a} (hG : ∀ i ∈ G, (x.keys i).isSome ∨ i = x.party) :
    S P (part x sid V G v a) (part (δ.at sid x) sid V G v a) Eq := by
  refine foldlM _ (fun a i hi => ?_) _
  obtain ⟨hn, hi⟩ := Finset.mem_erase.1 (Finset.mem_toList.1 hi)
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 ((hG i hi).resolve_right hn)
  have e1 : (x.keys i).getD 0 = k := by rw [hk]; rfl
  have e2 : ((δ.at sid x).keys i).getD 0 = k + δ.D sid i x.party := by simp [Shift.at, hk]
  rw [e1, e2]
  exact part_one f hn hk fun y => a.mapIdx fun c v => if x.party < i then v + nth y c else v - nth y c
theorem unmask (f : Fit δ z keys sid x) (i w a) :
    S (fun t => i ∉ p.C → ∃ k ∈ drawn keys sid i x.party, Carries (readerAt z keys 1 m) t sid i x.party k w)
      (unmask x sid i w a) (unmask (δ.at sid x) sid i w a)
      fun r r' => r' = r.map (· + δ.D sid i x.party) ∧ ∀ k ∈ r, Legit keys k sid i x.party := by
  have last {k κ} (h : Legit keys k sid i x.party) {P} : S P
      (Records.ask (.kappa k sid i x.party) >>= fun y => Pure.pure (if y = κ then some k else none))
      (Records.ask (.kappa (k + δ.D sid i x.party) sid i x.party) >>= fun y => Pure.pure (if y = κ then some (k + δ.D sid i x.party) else none))
      fun r r' => r' = r.map (· + δ.D sid i x.party) ∧ ∀ k ∈ r, Legit keys k sid i x.party :=
    (kappa h).any fun _ _ e => pure (by subst e; split <;> simp [h])
  by_cases hi : i ∈ p.C
  · have last' (k κ P) := by have := last (k := k) (κ := κ) (P := P) (.inl hi); rw [D_corrupt hi, add_zero] at this; exact this
    rw [show Records.unmask (δ.at sid x) sid i w a = Records.unmask x sid i w a from rfl, unmask_eq, D_corrupt hi]
    generalize (if i ∈ x.objected then a.getD (w.ct, w.c) else (w.ct, w.c)) = c
    generalize decide (w.spare = true ∨ i ∈ x.objected ∧ a.isSome) = b
    cases b
    · simp only [unmaskAt, Bool.false_eq_true, if_false]
      refine (decaps f.apart f.slot).any fun K _ e => ?_
      rw [e.1]
      exact (mask_any (y := (c.1, K)) e.2.1 (D_corrupt hi)).any fun _ _ e => by subst e; exact last' _ _ _
    · simp only [unmaskAt, if_true, pure_bind]
      exact mask_spare.any fun _ _ e => by subst e; exact last' _ _ _
  · refine some_of (P' := fun y : Key × Key × Key => fun t => (drawn keys sid i x.party = some y.1 ∧ w.spare = false ∧
      secret z (sid.1.record.keys x.party) w.ct = some y.2.1 ∧ w.c = y.1 + y.2.2) ∧
      (readerAt z keys 1 m).Val t (.mask false y.2.1 w.ct sid i x.party w.kappa) y.2.2) (fun t h => ?_)
      fun ⟨k, K, v⟩ => know fun ⟨hk, hs, hK, hc⟩ => ?_
    · obtain ⟨k, hk, c⟩ := h hi
      obtain ⟨hs, K, v, hK, hv, hc⟩ := c.2 f.honest
      exact ⟨(k, K, v), ⟨hk, hs, hK, hc⟩, hv⟩
    have ho : i ∉ x.objected := fun h => hi (f.objected i h)
    rw [show Records.unmask (δ.at sid x) sid i w a = Records.unmask x sid i w a from rfl, unmask_link a ho hs]
    simp only [unmaskAt, Bool.false_eq_true, if_false]
    refine (decaps f.apart f.slot).bind (P' := fun _ t => (readerAt z keys 1 m).Val t (.mask false K w.ct sid i x.party w.kappa) v)
      (fun _ _ _ h r => r.le.1 _ _ h) fun K' _ e => ?_
    obtain ⟨rfl, -, e⟩ := e
    obtain rfl := e K hK
    rw [lift_link hK]
    refine (mask_link hK).bind (P' := fun v' _ => v' = v ∧ True)
      (fun _ _ _ h r => ⟨(r.ask (x := .mask ..) trivial).2 _ h, trivial⟩) fun v' v'' e => know fun h => ?_
    subst h
    have e1 : w.c - v' = k := by rw [hc]; simp
    have e2 : w.c - v'' = k + δ.D sid i x.party := by rw [← e1, e]; abel
    rw [e1, e2]
    exact last (.inr hk)
theorem lasts_good {s : State p π} : Lasts z keys m (Good (readerAt z keys 1 m) enc s) := fun _ _ _ _ _ q g r => g.quiet q r
theorem test (f : Fit δ z keys sid x) {s : State p π} (out : ∀ i ∉ p.C, ∀ y ∈ s.dealer sid i, ∀ l, drawn keys sid i l = some (y.2.out l))
    (D h σ a) : S (Good (readerAt z keys 1 m) enc s) (test enc x sid D h σ a) (test enc (δ.at sid x) sid D h σ a)
      fun r r' => r'.1 = r.1 ∧ r'.2 = δ.at sid r.2 := by
  unfold Records.test
  dsimp only [Shift.at]
  let ρ := readerAt z keys 1 m
  let P (t : Pocket p π) := ∀ i ∉ p.C, ∀ w ∈ (h i).bind (·.wires x.party), ∃ k ∈ drawn keys sid i x.party, Carries ρ t sid i x.party k w
  have l : Lasts z keys m P := fun _ _ _ _ _ _ h r i hi w hw => let ⟨k, a, b⟩ := h i hi w hw; ⟨k, a, b.le r.le⟩
  refine (eachAny fun i => by cases h i; exacts [pure rfl, signedBy]).bind (P' := fun sg t => (∀ i, sg i) → P t)
    (fun t sg u g r hs i hi w hw => ?_) fun sg _ e => ?_
  · obtain ⟨k, hk, hw'⟩ := Option.bind_eq_some_iff.1 hw
    obtain ⟨v, v', -, e1, l2⟩ := r.each i
    rw [hk] at e1
    have g' := g.quiet (.each fun i => Quiet.elim (.pure _) fun _ => .signedBy ..) r
    obtain ⟨y, a1, -, a3⟩ := g'.head (l2.2 _ _ (e1.le.2 _ _ (e1.signedBy (hs i) hi)))
    exact ⟨_, out i hi y a1 _, a3 _ w hw'⟩
  subst e
  refine ite (fun _ => pure ⟨rfl, rfl⟩) fun hs => mono (P := P) ?_ (fun t h => h (by simpa using hs)) fun _ _ => id
  refine seq l (.each fun i => .elim (.pure _) fun _ => (Quiet.ask _).map _)
    (eachAny fun i => by cases h i; exacts [pure rfl, deal.map fun _ _ e => e ▸ rfl]) fun ok _ e => ?_
  subst e
  refine ite (fun _ => pure ⟨rfl, rfl⟩) fun _ => ite (fun _ => pure ⟨rfl, rfl⟩) fun _ => any (Q := fun v v' => ∀ i, v' i = (v i).map (· + δ.D sid i x.party) ∧
    ∀ k ∈ v i, Legit keys k sid i x.party) (each (Q := fun i (a b : Option Key) => b = a.map (· + δ.D sid i x.party) ∧ ∀ k ∈ a, Legit keys k sid i x.party)
      (fun i t a u hp r i' hi w hw => let ⟨k, a, b⟩ := hp i' hi w hw; ⟨k, a, b.le r.le⟩) fun i => ?_)
    fun ks ks' e => ?_
  · cases hw : (h i).bind (·.wires x.party) with
    | none => exact pure ⟨rfl, by simp⟩
    | some w => exact (unmask f i w (a i)).mono (fun t h hi => h i hi w hw) fun _ _ => id
  obtain rfl : ks' = fun i => (ks i).map (· + δ.D sid i x.party) := funext fun i => (e i).1
  refine ite' (by simp [Finset.Nonempty]) (fun _ => any (eachAny fun i => ite' (by simp) (fun _ => sign) fun _ => pure rfl) fun _ _ e =>
    pure ⟨by rw [e], ?_⟩) fun _ => any (eachAny fun i => ?_) fun _ _ e => pure ⟨rfl, ?_⟩
  · dsimp only
    congr 2
    ext; simp
  · dsimp only
    cases hk : ks i with
    | none => exact pure rfl
    | some k =>
      cases (h i).bind (·.wires x.party) with
      | none => exact pure rfl
      | some w => exact (stream ((e i).2 k hk)).map fun _ _ e => by rw [e]
  · subst e
    simp only [Option.isSome_map]
    split <;> rfl
theorem checkRecord {u R links} : S P (checkRecord enc u R links) (checkRecord enc u R links) Eq :=
  (eachAny fun _ => signedBy).map fun _ _ e => by rw [e]
theorem reach {σ R} (h : Slots z σ) : S P (reach σ x R) (reach σ x R) fun r r' =>
    r' = r.map (fun links j => (links j).map (δ.lift z (R.keys j))) ∧ ∀ links ∈ r, ∀ j, ∀ y ∈ links j, δ.Plain z (R.keys j) y := by
  refine map (mono (each (P := fun _ => True) (Q := fun j (a b : Option (π.kem.CT × Key)) => b = a.map (δ.lift z (R.keys j)) ∧
    ∀ y ∈ a, δ.Plain z (R.keys j) y) (fun _ _ _ _ _ _ => trivial) fun j => ite (fun _ => linkTo h) fun _ => pure ⟨rfl, nofun⟩)
    (fun _ _ => trivial) fun _ _ => id) fun a b e => ?_
  obtain rfl : b = _ := funext fun j => (e j).1
  simp only [Option.map_eq_none_iff]
  split
  · exact ⟨rfl, nofun⟩
  · exact ⟨rfl, fun _ h j => by cases h; exact (e j).2⟩
theorem hand {V links share} (h : ∀ j, ∀ y ∈ links j, δ.Plain z (sid.1.taker j) y) :
    S P (hand enc x sid V links share) (hand enc x sid V (fun j => (links j).map (δ.lift z (sid.1.taker j))) share) Eq := by
  unfold Records.hand
  refine any (Q := Eq) (eachAny fun j => ?_) fun a _ e => ?_
  · cases hj : links j with
    | none => simp only [hj]; exact pure rfl
    | some y =>
      simp only [hj, Option.map_some, Option.elim]
      exact (give (h j y hj)).map fun _ _ e => by rw [e]; rfl
  · subst e; exact sign.any fun _ _ e => pure (by rw [e])
theorem arrive {σ j V links gifts} (h : Slots z σ) : S P (arrive enc σ j sid V links gifts) (arrive enc σ j sid V links gifts) Eq := by
  by_cases k : ∃ old R r, sid.1 = .reshare old R r
  swap
  · rw [arrive_other enc σ j fun a b c e => k ⟨a, b, c, e⟩]; exact pure rfl
  obtain ⟨job, M⟩ := sid
  obtain ⟨old, R, r, rfl⟩ := k
  rw [arrive_reshare]
  cases hb : σ.slot _ with
  | none => exact pure rfl
  | some b =>
    refine checkRecord.any fun _ _ e => ?_
    subst e
    refine ite (fun _ => map (Q := Eq) ?_ fun _ _ e => by rw [e]) fun _ => pure rfl
    rw [gather_eq]
    refine eachAny fun i => ?_
    rcases gifts i with _ | g
    · exact pure rfl
    refine signedBy.any fun _ _ e => ?_
    subst e
    refine ite (fun _ => ?_) fun _ => pure rfl
    rcases g.1 j with _ | w
    · exact pure rfl
    refine (decaps h.1 (h.2 b _ (Drawn.slot_eq hb))).any fun K _ e => ?_
    rw [e.1]
    exact (give (y := (w.1, K)) (sid := (.reshare old R r, M)) e.2.1).map fun _ _ e => by rw [e]
end Sim₂
end Gyre.Records
