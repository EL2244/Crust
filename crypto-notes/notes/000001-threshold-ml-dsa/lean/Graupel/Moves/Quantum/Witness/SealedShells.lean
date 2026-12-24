import Graupel.Moves.Quantum.Statement.Capsules
import Graupel.Moves.Quantum.Witness.SealedTools
/-! # The stores on the box never hold the hidden secret of a slot as a string -/
noncomputable section
namespace Graupel.Reshare.Moves.Steady.Control.Slots
open Classical Finset Function Common Graupel.Reshare.Moves.Control.Paths
open Adaptive.Tables (Box)
variable {E : Evaluator} {L : Line} {kem : Kem} {σ : Seeded kem} {n : L.Place → ℕ} {F : Prims E L kem.CT}
  (pub : (box L σ n).Public) (e : Slot L n) (r : L.Place)

/-- No string stands beside the capsule of e. The box names this capsule for its receiver, and it shows no end of e. -/
def boxing {G : Type} {RG : G → Type} (u : Rule RG ℕ) : Rule (Box.Call.Reply (box L σ n) RG) ℕ := ⟨fun
    | .hash p x => fun _ => ∀ j k, p j = .str k → sentIn (Twin.input x) ≠ some (pub.2 e)
    | _ => fun _ => True, fun
    | .hash .. => fun m _ m' => m' = m
    | .open b c => fun m w m' => m' = m ∧ (b = e.1 → c = pub.2 e → w.isLeft)
    | .sender e' => fun m w m' => m' = m ∧ (kem.encaps (pub.1 e'.1) w).1 ≠ pub.2 e
    | .receiver b => fun m _ m' => m' = m ∧ b ≠ e.1
    | .other z => u.rel z⟩
abbrev aim : kem.CT × Key := (pub.2 e, 0)
abbrev spots := spare coinSpot (badSpot (aim pub e) r pub.1)
abbrev narrow := boxing pub e (spots pub e r)
/-- Coins of a capsule cost at most one, and they do not give the capsule of e. -/
def paid : (x : PrfIn kem.CT) → ℕ → x.Ans → ℕ → Prop
  | .capsule _ _ k _ => fun m u m' => m - 1 ≤ m' ∧ (0 < m → (kem.encaps (pub.1 (place r k)) u).1 ≠ pub.2 e)
  | _ => fun m _ m' => m' = m
structure Kept (live : Bool) (t : Shell kem n) : Prop where
  (keys : t.v.keys = pub.1) (start : ∀ d, (t.v.start d).sent = fun _ _ => none) (none : live → t.v.fallen = ∅)
  wait : live → ∀ d ρ k c, (t.v.ring d).sent ρ k = some c → c.1 = pub.2 e → ∃ s, t.v.dest d ρ k = some s ∧ ∃ u ∈ t.used, u.1.1 = s ∧ pub.2 u.1 = c.1
  used : ∀ u ∈ t.used, ∀ me fresh k tid, u.2.2 = .capsule me fresh k tid → u.1.1 = place r k
  coins : ∀ e' u, t.coins e' = some u → (kem.encaps (pub.1 e'.1) u).1 ≠ pub.2 e
/-- The state has a longer log, and perhaps other noted inputs. -/
def Same (t t' : Shell kem n) : Prop := t'.used = t.used ∧ t'.coins = t.coins ∧ Ext (fun _ => True) t.v t'.v
variable {pub e r} {t : Shell kem n} {b back : Bool} {m : ℕ}
theorem Same.trans {t' t''} (h : Same t t') (h' : Same t' t'') : Same t t'' := ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h.2.2.trans h'.2.2⟩
theorem Kept.same (h : Kept pub e r b t) {t'} (s : Same t t') : Kept pub e r b t' := by
  obtain ⟨_, _, _, _⟩ := t'
  obtain ⟨rfl, rfl, l, rfl, -⟩ := s
  exact ⟨h.keys, h.start, h.none, h.wait, h.used, h.coins⟩
theorem walk_own' (h x) : Walk (narrow pub e r) (spot (.own (.inl (h, x)))) m fun z => paid pub e r x m z.1 z.2 :=
  ⟨trivial, fun _ _ u => by cases x <;> first | exact (if_neg id).mp u | exact ⟨((if_pos trivial).mp u).1.ge, ((if_pos trivial).mp u).2⟩⟩
theorem walk_plain' {k x} (hx : sentIn (Twin.input x) ≠ some (pub.2 e)) : Walk (narrow pub e r) (plain pub t k x) m fun z => z.2 = m := by
  unfold plain
  cases Option.map _ _
  exacts [⟨fun _ _ _ => hx, fun _ _ => id⟩, walk_own' _ (Twin.input x)]
theorem walk_pub {k x} (hx : sentIn x ≠ some (pub.2 e)) : Walk (narrow pub e r) ((shelled pub t).pub k x) m fun z => paid pub e r x m z.1 z.2 := by
  cases x <;> first | exact walk_plain' (x := (_, _, _, _, _)) hx | exact walk_own' ..
theorem walk_tabled (v h k x) : Walk (narrow pub e r) ((tabled (spot (σ := σ) (n := n))).secret v h k x) m fun z => paid pub e r x m z.1 z.2 := by
  have own := walk_own' (pub := pub) (e := e) (r := r) (m := m) (.inr h) x
  have base (c) (x : PrfInput) : Walk (narrow pub e r) (match x with
      | .pad i j k x => Wide.part k <$> spot (.pad c ((k, x), i, j)) | .gate i j d l => spot (.gate ((i, j), d, l))
      | .coins i s u x => spot (.coins ⟨c, i, s, u, x⟩) : Boxed σ n x.Ans) m fun z => z.2 = m := by
    cases x <;> exact ⟨trivial, fun _ _ e => (if_neg id).mp e⟩
  rcases h with _ | ⟨⟨_, _⟩, _⟩ | _ | _ | _ <;> rcases x with _ | _ | _ | _ | ⟨_, _, _ | _ | _, _⟩ | _ | _ | _ <;> first
    | exact own | exact walk_ite (fun _ => base ..) fun _ => own | exact walk_ite (fun _ => ⟨trivial, fun _ _ e => (if_neg id).mp e⟩) fun _ => own
variable (h : Kept pub e r b t)
include h
theorem walk_secret' {v l k x} (hx : sentIn x ≠ some (pub.2 e)) :
    Walk (narrow pub e r) ((shelled pub t).secret v l k x) m fun z => paid pub e r x m z.1 z.2 := by
  refine walk_ite (fun _ => ?_) fun _ => walk_pub hx
  cases x
  case capsule me fresh j tid =>
    dsimp only
    cases i : Option.bind _ _ with
    | none => exact walk_tabled ..
    | some u =>
      obtain ⟨y, a, c⟩ := Option.bind_eq_some_iff.1 i
      exact ⟨Nat.sub_le .., fun _ => h.used y (List.mem_of_find?_eq_some a) _ _ _ _ (by simpa using List.find?_some a) ▸ h.coins _ _ c⟩
  all_goals exact walk_tabled ..
theorem walk_peek {v : Vault L kem} {k x} (hx : sentIn x ≠ some (pub.2 e)) :
    Walk (narrow pub e r) (v.peek (shelled pub t) k x) m fun z => paid pub e r x m z.1 z.2 := by
  unfold Vault.peek
  cases v.shown k x
  exacts [walk_pub hx, walk_secret' h hx]
theorem walk_need {d ek u k x last} (hx : ∀ a b c lo hi, x ≠ .pair a b c lo hi) :
    Walk (narrow pub e r) (needs pub back d ek (.prf u k x) (t, last)) m fun z => paid pub e r x m z.1.1 z.2 ∧ Same t z.1.2.1 ∧ z.1.2.2 = x := by
  have a : sentIn x ≠ some (pub.2 e) := by cases x <;> first | exact (hx _ _ _ _ _ rfl).elim | exact nofun
  have : needs pub back d ek (.prf u k x) (t, last) = (fun r => (r.1, { t with v := r.2 }, x)) <$> supply (shelled pub t) d ek (.prf u k x) t.v := by
    cases u <;> cases x <;> first | rfl | exact (hx _ _ _ _ _ rfl).elim
  rw [this]
  simp only [supply, Vault.read]
  split
  · refine Walk.map (walk_ite (fun _ => Walk.map ((walk_secret' h a).mono fun _ u => ⟨u, ⟨rfl, rfl, ?_⟩, rfl⟩)) fun _ =>
      Walk.map (Walk.map ((walk_peek h a).mono fun _ u => ⟨u, ⟨rfl, rfl, [_, _], rfl, fun _ _ => trivial⟩, rfl⟩)))
    dsimp only; split_ifs
    exacts [.refl _, ⟨[_], rfl, fun _ _ => trivial⟩]
  · exact Walk.map (Walk.map (Walk.map ((walk_peek h a).mono fun _ u => ⟨u, ⟨rfl, rfl, [_], rfl, fun _ _ => trivial⟩, rfl⟩)))
omit h in
theorem walk_named {e' p x} (hp : ∀ k, p ≠ .str k) : Walk (narrow pub e r) (named pub back t e' p x) m fun z => z.2 = m ∧ Same t z.1.2 :=
  walk_ite (fun _ => Walk.map ((walk_own' _ (Twin.input x)).mono fun _ u => ⟨u, rfl, rfl, .refl _⟩))
    fun _ => ⟨fun _ k u => (hp k u).elim, fun _ _ u => ⟨u, rfl, rfl, .refl _⟩⟩
theorem Kept.after {t'} (s : Same t t') {d g x} (a : ∀ ρ me fresh k tid dest, x ≠ .send ρ me fresh k tid dest)
    (sub : ∀ ρ k c, g.sent ρ k = some c → (t.v.ring d).sent ρ k = some c) : Kept pub e r b { t' with v := t.v.after t'.v d g x } := by
  obtain ⟨_, _, _, _⟩ := t'
  obtain ⟨rfl, rfl, l, rfl, -⟩ := s
  have wait (live : b) (d' ρ k c) (i : (update t.v.ring d g d').sent ρ k = some c) := h.wait live d' ρ k c (by
    by_cases e : d' = d
    · subst e; exact sub _ _ _ (by simpa using i)
    · simpa [e] using i)
  cases x
  case send => exact (a _ _ _ _ _ _ rfl).elim
  case link => unfold Vault.after; dsimp only; split <;> exact ⟨h.keys, h.start, h.none, wait, h.used, h.coins⟩
  all_goals exact ⟨h.keys, h.start, h.none, wait, h.used, h.coins⟩
omit h
theorem put_eq {β : Type} {f : ℕ → Number → Option β} {ρ k a ρ' k'} : put f ρ k a ρ' k' = if ρ' = ρ ∧ k' = k then a else f ρ' k' := by
  by_cases p : ρ' = ρ
  · subst p; by_cases q : k' = k
    · subst q; simp [put]
    · simp [put, q]
  · simp [put, p]
theorem walk_dite {Q α τ : Type} {R : Q → Type} {u : Rule R τ} {c : Prop} [Decidable c] {p : c → Prog Q R α} {p' : ¬ c → Prog Q R α} {s P}
    (a : ∀ h, Walk u (p h) s P) (b : ∀ h, Walk u (p' h) s P) : Walk u (if h : c then p h else p' h) s P := by
  split_ifs with h
  exacts [a h, b h]
theorem walk_key (apart : Box.Distinct pub) (h : Kept pub e r true t) {d ek x a} (room : a ≤ m)
    (pre : (sending (E := E) e.1 (pub.2 e) r d).pre (.key x) a) : Walk (narrow pub e r) (shells pub back F (.inl (.key d ek x)) t) m fun z =>
      ∃ a', (sending (E := E) e.1 (pub.2 e) r d).rel (.key x) a z.1.1 a' ∧ a' ≤ z.2 ∧ Kept pub e r true z.1.2 := by
  refine Walk.map ?_
  by_cases paired : Paired x
  swap
  · obtain ⟨only, same⟩ := store_plain (F := F) (i := d.2) (g := t.v.ring d) paired
    refine (Walk.serve' (u := ⟨fun x _ => _, fun _ _ _ _ => True⟩) (Sim := fun _ (y : Shell kem n × _) m' => m' = m ∧ Same t y.1) ?_ (only.leaves same)
      ⟨rfl, rfl, rfl, .refl _⟩).mono fun z ⟨_, u, v, w⟩ => ⟨a, ?_, v ▸ room, h.after w (fun _ _ _ _ _ _ e => paired (e ▸ trivial)) fun _ _ _ i => u.2 ▸ i⟩
    · rintro _ _ ⟨t', last⟩ _ ⟨rfl, s⟩ ⟨u, k, x, rfl, c⟩
      refine (walk_need (h.same s) fun _ _ _ _ _ e => by subst e; exact c).mono fun z v => ⟨(), trivial, ?_, s.trans v.2.1⟩
      cases x <;> first | exact c.elim | exact v.1
    · cases x <;> first | exact (paired trivial).elim | rfl
  cases x
  all_goals first | exact False.elim paired | skip
  · rename_i ρ me fresh k tid _
    obtain ⟨pos, rfl⟩ := pre
    obtain ⟨_, _, i⟩ := store_coins (F := F) d.2 ρ me fresh k tid (place r k) (t.v.ring d)
    rw [i]
    refine Walk.bind (walk_need h nofun) ?_
    rintro ⟨⟨u, ⟨_, _, _, _⟩, _⟩, m'⟩ ⟨⟨less, good⟩, ⟨rfl, rfl, l, rfl, -⟩, rfl⟩
    have fin {c : kem.CT × Key} {v : Vault L kem} {used noted} (ring : v.ring = t.v.ring) (keys : v.keys = t.v.keys) (start : v.start = t.v.start)
        (fallen : v.fallen = t.v.fallen) (sub : ∀ y ∈ t.used, y ∈ used) (new : ∀ y ∈ used, y ∈ t.used ∨ y.1.1 = place r k ∧ y.2.2 = .capsule me fresh k tid)
        (own : c.1 = pub.2 e → ∃ y ∈ used, y.1.1 = place r k ∧ pub.2 y.1 = c.1) : Kept pub e r true
          ⟨t.v.after v d { t.v.ring d with sent := put (t.v.ring d).sent ρ k (some c) } (.send ρ me fresh k tid (place r k)), used, t.coins, noted⟩ := by
      refine ⟨keys.trans h.keys, start ▸ h.start, fallen ▸ h.none, fun _ d' ρ' k' c' i j => ?_, fun y a _ _ _ _ j => (new y a).elim
        (fun a => h.used y a _ _ _ _ j) fun a => by rw [a.2] at j; cases j; exact a.1, h.coins⟩
      simp only [Vault.after, ring, h.none rfl, notMem_empty, if_false] at i ⊢
      have old (i) := (h.wait rfl d' ρ' k' c' i j).imp fun _ a => And.intro a.1 (a.2.imp fun y a => And.intro (sub y a.1) a.2)
      by_cases e : d' = d
      · subst e
        simp only [update_self, put_eq] at i ⊢
        split_ifs at i ⊢
        exacts [by cases i; exact ⟨_, rfl, own j⟩, old i]
      · simp only [update_of_ne e] at i ⊢
        exact old i
    refine walk_bind.2 ?_
    simp only [needs]
    refine walk_dite (fun _ => ?_) fun _ => ?_
    · refine ⟨a - 1, ⟨rfl, fun ne i => ne (congrArg Sigma.fst (apart _ _ i))⟩, (Nat.sub_le_sub_right room 1).trans less,
        fin rfl rfl rfl rfl (fun _ => .tail _) (fun y a => (List.mem_cons.1 a).elim (fun a => .inr (a ▸ ⟨rfl, rfl⟩)) .inl) fun _ => ⟨_, .head _, rfl, rfl⟩⟩
    · have good := good (pos.trans_le room)
      simp only [supply, h.none rfl, notMem_empty, if_false, h.keys]
      exact ⟨a - 1, ⟨rfl, fun _ => good⟩, (Nat.sub_le_sub_right room 1).trans less,
        fin rfl h.keys.symm rfl (h.none rfl).symm (fun _ => id) (fun _ => .inl) fun i => (good i).elim⟩
  · rename_i ρ me k tid got
    unfold store
    dsimp only
    cases i : (t.v.ring d).sent ρ k with
    | none => exact ⟨a, rfl, room, h.after ⟨rfl, rfl, .refl _⟩ nofun fun _ _ _ => id⟩
    | some c =>
      have sent (x y : Number) (ne : x ≠ y) (u v : kem.CT) : sentIn (.pair x y tid (if x < y then u else v) (if x < y then v else u)) = some u := by
        by_cases p : x < y <;> simp [sentIn, p]
      have flip {β : Type} (u v : β) : (if me < k then u else v) = if k < me then v else u := by
        rcases lt_or_gt_of_ne pre.1 with p | p <;> simp [p, p.not_gt]
      refine Walk.bind (P := fun z => z.2 = m ∧ Same t z.1.2.1) ?_ ?_
      · simp only [needs]
        split
        · exact Walk.map (walk_named nofun)
        · rename_i none'
          refine Walk.map ((walk_plain' fun j => ?_).mono fun _ u => ⟨u, rfl, rfl, .refl _⟩)
          obtain ⟨s, p, y, q⟩ := h.wait rfl d ρ k c i (Option.some.inj ((sent me k pre.1.symm ..).symm.trans j))
          rw [p, Option.bind_some, List.find?_eq_none] at none'
          exact none' y q.1 (by simpa using q.2)
      rintro ⟨⟨_, t₁, _⟩, _⟩ ⟨rfl, s₁⟩
      refine walk_bind.2 (walk_bind.2 ⟨trivial, ?_⟩)
      have fin {t₂ : Shell kem n} (s₂ : Same t₁ t₂) {g : Ring kem} (u : g.sent = put (t.v.ring d).sent ρ k none) :=
        h.after (s₁.trans s₂) (d := d) (g := g) (x := .link ρ me k tid got) nofun fun _ _ _ j => by
          rw [u, put_eq] at j; split_ifs at j; exact j
      rintro (e' | key) _ ⟨rfl, left⟩
      · exact Walk.map ((walk_named (p := .got e') nofun).mono fun _ u => ⟨a, rfl, u.1 ▸ room, fin u.2 rfl⟩)
      · refine Walk.map ((walk_plain' fun j => ?_).mono fun _ u => ⟨a, rfl, u ▸ room, fin ⟨rfl, rfl, .refl _⟩ rfl⟩)
        rw [Twin.input, flip c.1, flip got, sent k me pre.1] at j
        exact Bool.false_ne_true (left (by_contra fun ne => pre.2 ne (Option.some.inj j)) (Option.some.inj j))
theorem walk_senders (d : Seat L) (l : List (Slot L n × Seat L × PrfIn kem.CT)) (c : Slot L n → Option Key)
    (h : ∀ e' u, c e' = some u → (kem.encaps (pub.1 e'.1) u).1 ≠ pub.2 e) : Walk (narrow pub e r)
    (l.foldlM (fun (c : Slot L n → Option Key) y => if y.1.1 = d ∨ y.2.1 = d then (fun (u : Key) => update c y.1 (some u)) <$>
      call (Box.Call.sender y.1) else pure c) c : Boxed σ n _) m fun z => z.2 = m ∧ ∀ e' u, z.1 e' = some u → (kem.encaps (pub.1 e'.1) u).1 ≠ pub.2 e := by
  induction l generalizing c with
  | nil => exact ⟨rfl, h⟩
  | cons y l ih =>
    rw [List.foldlM_cons]
    refine walk_bind.2 (walk_ite (fun _ => ⟨trivial, ?_⟩) fun _ => ih c h)
    rintro u _ ⟨rfl, good⟩
    refine ih _ fun e' u' i => ?_
    dsimp only at i
    by_cases p : e' = y.1
    · subst p; rw [update_self] at i; cases i; exact good
    · exact h e' u' (by rwa [update_of_ne p] at i)
theorem paid_coins {x w a m'} (p : paid pub e r x m w m') (room : a ≤ m) : ∃ a', Moves.Control.Paths.coins (aim pub e) r pub.1 x a w a' ∧ a' ≤ m' := by
  cases x
  case capsule => exact ⟨_, ⟨rfl, fun pos => p.2 (pos.trans_le room)⟩, (Nat.sub_le_sub_right room 1).trans p.1⟩
  all_goals exact ⟨a, rfl, p ▸ room⟩
/-- The stores on the box follow the rule on the calls to the stores. -/
theorem walk_door (apart : Box.Distinct pub) {x} {a : Bool × ℕ} (h : Kept pub e r a.1 t) (room : a.2 ≤ m)
    (pre : (doors e.1 (aim pub e) r pub.1 E).pre x a) : Walk (narrow pub e r) (shells pub back F (.inl x) t) m fun z =>
      ∃ a', (doors e.1 (aim pub e) r pub.1 E).rel x a z.1.1 a' ∧ Kept pub e r a'.1 z.1.2 ∧ a'.2 ≤ z.2 := by
  obtain ⟨b, a⟩ := a
  rcases x with ⟨d, ek, x⟩ | ⟨k, x⟩ | ⟨d, _⟩ | _ | _
  · obtain ⟨rfl : b = true, pre⟩ := pre
    exact (walk_key apart h room pre).mono fun _ ⟨a', u, v, w⟩ => ⟨(true, a'), ⟨rfl, u⟩, w, v⟩
  · exact Walk.map (Walk.map ((walk_peek h pre).mono fun _ u => let ⟨a', v, w⟩ := paid_coins u room
      ⟨(b, a'), ⟨rfl, v⟩, h.same ⟨rfl, rfl, [_], rfl, fun _ _ => trivial⟩, w⟩))
  · refine ⟨trivial, ?_⟩
    rintro seed _ ⟨rfl, ne⟩
    refine (walk_senders d _ _ h.coins).bind fun z u => ⟨_, ⟨rfl, ne, h.start d⟩, ⟨?_, ?_, nofun, nofun, h.used, u.2⟩, u.1 ▸ room⟩
    all_goals cases t.v.origin d <;> first | exact h.keys | exact h.start
  · exact ⟨_, rfl, ⟨h.keys, h.start, h.none, h.wait, h.used, h.coins⟩, room⟩
  · exact ⟨_, rfl, ⟨h.keys, h.start, h.none, fun _ d _ _ _ i => by simp [picked, h.start d] at i, h.used, h.coins⟩, room⟩
end Graupel.Reshare.Moves.Steady.Control.Slots
