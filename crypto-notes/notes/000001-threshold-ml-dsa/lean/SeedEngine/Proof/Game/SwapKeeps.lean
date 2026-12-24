import SeedEngine.Proof.Game.SwapDefs
/-! Steps that show nothing new. -/
noncomputable section
namespace SeedEngine.Proof.Game.Swap
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}
variable {s : Vault G} {rid : G.Dg} {B : G.Record}

theorem Grows.refl (h : Kept X M s rid B) : Grows M s rid B B :=
  ⟨rfl, rfl, rfl, rfl, fun _ => rfl, le_rfl, fun _ _ => rfl, h.own, id, h.spoiled, h.late⟩

/-- A step that keeps the known streams and the records. -/
theorem Follows.of_records (hs : Inv X M s) {F : G.Func} (ht : Tables F) (hk : s.F.known.isSome → F.known = s.F.known)
    (hr : F.records = s.F.records) : Follows M s F :=
  ⟨ht, hk, fun _ h => hr ▸ h, fun rid B h => ⟨B, hr ▸ h, Grows.refl (hs.kept rid B h)⟩⟩

/-- A step that changes one record. -/
theorem Follows.of_note (hs : Inv X M s) {F : G.Func} (ht : Tables F) (hk : F.known = s.F.known) {B' : G.Record}
    (hB : s.F.records rid = some B) (hr : F.records = update s.F.records rid (some B')) (hg : Grows M s rid B B') :
    Follows M s F := by
  refine ⟨ht, fun _ => hk, fun n h => ?_, fun n C h => ?_⟩
  · rw [hr, update_of_ne (fun e => by rw [e, hB] at h; cases h), h]
  · by_cases e : n = rid
    · subst e
      obtain rfl : B = C := Option.some.inj (hB.symm.trans h)
      exact ⟨B', by rw [hr, update_self], hg⟩
    · exact ⟨C, by rw [hr, update_of_ne e, h], Grows.refl (hs.kept n C h)⟩

/-- The tables after a change of one record that keeps its request. -/
theorem Tables.of_note {F F' : G.Func} (ht : Tables F) {B' : G.Record} (hB : F.records rid = some B) (hq : B'.req = B.req)
    (hr : F'.records = update F.records rid (some B')) (h1 : ∀ i, (F'.salt i).isSome → (F.salt i).isSome)
    (h2 : F'.known = F.known) (h3 : F'.store = F.store) (h4 : F'.went = F.went)
    (h5 : ∀ g o k u y, F'.made g = some o → o k u = some y → y.2 ∈ (G.kind k).W) : Tables F' := by
  refine ⟨fun i h => h2 ▸ ht.salt i (h1 i h), h3 ▸ ht.store, h5, fun i n y h => ?_⟩
  obtain ⟨C, a, b⟩ := ht.went i n y (h4 ▸ h)
  by_cases e : y.2 = rid
  · obtain rfl : B = C := Option.some.inj (hB.symm.trans (e ▸ a))
    exact ⟨B', by rw [hr, e, update_self], hq ▸ b⟩
  · exact ⟨C, by rw [hr, update_of_ne e, a], b⟩

theorem plug_streams {k} (hk : s.F.known = some k) (ω : Omega G) (rid : G.Dg) {P : G.Program} :
    (plug s ω).F.streams P rid = pick (ω.1 rid) (k P rid) := by
  show pick (ω.1 rid) (s.F.known.getD _ P rid) = _
  rw [hk]; rfl

theorem Kept.good (hX : X.Ok M) (h : Kept X M s rid B) : B.req.prog.Good (M B.req.prog) X := (hX.good _ _ h.parse).1

/-- The hands of both sides differ in matched pieces only. -/
theorem Kept.alike (h : Kept X M s rid B) {ω ω' : Omega G}
    (e : some ((M B.req.prog).rest ((plug s ω).F.streams B.req.prog rid)) = s.pin rid)
    (e' : some ((M B.req.prog).rest ((plug s ω').F.streams B.req.prog rid)) = s.pin rid) :
    (M B.req.prog).Alike (B.hand ((plug s ω).F.streams B.req.prog rid)) (B.hand ((plug s ω').F.streams B.req.prog rid)) := by
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 h.known
  refine ⟨?_, Option.some.inj (e.trans e'.symm), rfl, rfl⟩
  show Setting.known ((plug s ω).F.streams B.req.prog rid) = Setting.known ((plug s ω').F.streams B.req.prog rid)
  rw [plug_streams hk, plug_streams hk, known_pick, known_pick]

/-- After all have joined, the value that stands for missing private values is not read. -/
theorem privs_eq (ok : G.Ok) (hP : B.req.prog.Shape X) (hj : B.Joined) (x x' : G.Priv) :
    ∀ j ∈ B.req.prog.preparers, j ∉ G.plus.1 → B.privs x j = B.privs x' j := fun j a b => by
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (hj j (hP.preparers.1 a) fun c => b (ok.within c))
  simp only [Record.privs, hy, Option.getD_some]

section Grows
variable {B' : G.Record}

theorem Grows.hand (h : Grows M s rid B B') (t : G.Sets → G.Stream) : B'.hand t = B.hand t := by
  simp only [Record.hand, h.req, h.car, h.las]

theorem Grows.privs (h : Grows M s rid B B') (hj : B.Joined) (x : G.Priv) : B'.privs x = B.privs x := by
  funext j; simp only [Record.privs, h.priv hj]

theorem Grows.joined (h : Grows M s rid B B') (hj : B.Joined) : B'.Joined := by
  simpa only [Record.Joined, h.req, h.priv hj] using hj

theorem Grows.truth (h : Grows M s rid B B') (hj : B.Joined) {p : G.Place} (hp : B.req.prog.round p ≤ B.stage + 1)
    (t : G.Sets → G.Stream) (x : G.Priv) : B'.req.prog.truth (B'.hand t) (B'.privs x) (B'.run t x) p =
      B.req.prog.truth (B.hand t) (B.privs x) (B.run t x) p := by
  simp only [Record.run, h.hand, h.privs hj, h.req]
  exact truth_before (run_before h.stage h.named hp _ _)
end Grows

theorem Follows.back {F : G.Func} (h : Follows M s F) {B' : G.Record} (hB : F.records rid = some B') :
    ∃ B, s.F.records rid = some B ∧ Grows M s rid B B' := by
  cases e : s.F.records rid with
  | none => rw [h.empty rid e] at hB; cases hB
  | some B =>
    obtain ⟨C, a, b⟩ := h.grows rid B e
    obtain rfl : B' = C := Option.some.inj (hB.symm.trans a)
    exact ⟨B, rfl, b⟩

theorem Follows.streams {F : G.Func} (h : Follows M s F) (hk : s.F.known.isSome) (ω : Omega G) :
    (plug (plug { s with F := F } blankΩ) ω).F.streams = (plug s ω).F.streams := by
  funext P n
  show pick (ω.1 n) (F.known.getD _ P n) = pick (ω.1 n) (s.F.known.getD _ P n)
  rw [h.known hk]; rfl

theorem Follows.left (hs : Inv X M s) {F : G.Func} (h : Follows M s F) (ω : Omega G) :
    Left M (plug (plug { s with F := F } blankΩ) ω) ↔ Left M (plug s ω) := by
  have key : ∀ n B B', Kept X M s n B → Grows M s n B B' →
      ((some ((M B'.req.prog).rest ((plug (plug { s with F := F } blankΩ) ω).F.streams B'.req.prog n)) = s.pin n ∧
      (∀ y l x, s.log n y = some l →
        actual B'.req.prog ((plug (plug { s with F := F } blankΩ) ω).world n B') (B'.privs x) l.1 l.2.1 y = l.2.2) ∧
      ∀ a, s.opened n = some a → ∀ p, B'.req.prog.Matched p → ¬ B'.req.prog.Loose p →
        (M B'.req.prog).piece (pick a ((plug (plug { s with F := F } blankΩ) ω).F.streams B'.req.prog n)) p =
          (M B'.req.prog).piece ((plug (plug { s with F := F } blankΩ) ω).F.streams B'.req.prog n) p) ↔
      (some ((M B.req.prog).rest ((plug s ω).F.streams B.req.prog n)) = s.pin n ∧
      (∀ y l x, s.log n y = some l → actual B.req.prog ((plug s ω).world n B) (B.privs x) l.1 l.2.1 y = l.2.2) ∧
      ∀ a, s.opened n = some a → ∀ p, B.req.prog.Matched p → ¬ B.req.prog.Loose p →
        (M B.req.prog).piece (pick a ((plug s ω).F.streams B.req.prog n)) p =
          (M B.req.prog).piece ((plug s ω).F.streams B.req.prog n) p)) := by
    intro n B B' k g
    have w : (plug (plug { s with F := F } blankΩ) ω).world n B' = (plug s ω).world n B := by
      simp only [Vault.world, h.streams k.known, g.hand, g.req]; rfl
    rw [w, h.streams k.known, g.req]
    refine and_congr_right' (and_congr_left' (forall₃_congr fun y l x => imp_congr_right fun e => ?_))
    rw [g.privs (k.log y l e).1]
  refine ⟨fun a n B hB => ?_, fun a n B' hB => ?_⟩
  · obtain ⟨B', b, g⟩ := h.grows n B hB
    exact (key n B B' (hs.kept n B hB) g).1 (a n B' b)
  · obtain ⟨B, b, g⟩ := h.back hB
    exact (key n B B' (hs.kept n B b) g).2 (a n B b)

theorem Follows.right (hs : Inv X M s) {F : G.Func} (h : Follows M s F) (ω : Omega G) :
    Right M (plug (plug { s with F := F } blankΩ) ω) ↔ Right M (plug s ω) := by
  have key : ∀ n B B', Kept X M s n B → Grows M s n B B' →
      ((some ((M B'.req.prog).rest ((plug (plug { s with F := F } blankΩ) ω).F.streams B'.req.prog n)) = s.pin n ∧
      ∀ p l x, s.asked n p → s.log n (.prog p) = some l →
        B'.req.prog.truth (B'.hand ((plug (plug { s with F := F } blankΩ) ω).F.streams B'.req.prog n)) (B'.privs x)
          (B'.run ((plug (plug { s with F := F } blankΩ) ω).F.streams B'.req.prog n) x) p = l.2.2) ↔
      (some ((M B.req.prog).rest ((plug s ω).F.streams B.req.prog n)) = s.pin n ∧
      ∀ p l x, s.asked n p → s.log n (.prog p) = some l →
        B.req.prog.truth (B.hand ((plug s ω).F.streams B.req.prog n)) (B.privs x)
          (B.run ((plug s ω).F.streams B.req.prog n) x) p = l.2.2)) := by
    intro n B B' k g
    rw [h.streams k.known]
    refine and_congr (by rw [g.req]) (forall₃_congr fun p l x => imp_congr_right fun a => imp_congr_right fun e => ?_)
    rw [g.truth (k.log _ l e).1 (k.asked p a).2, g.req]
  refine ⟨fun a n B hB => ?_, fun a n B' hB => ?_⟩
  · obtain ⟨B', b, g⟩ := h.grows n B hB
    exact (key n B B' (hs.kept n B hB) g).1 (a n B' b)
  · obtain ⟨B, b, g⟩ := h.back hB
    exact (key n B B' (hs.kept n B b) g).2 (a n B b)

theorem Follows.keeps (hs : Inv X M s) {F : G.Func} (h : Follows M s F) :
    Inv X M (plug { s with F := F } blankΩ) ∧
      (fun ω => Left M (plug (plug { s with F := F } blankΩ) ω)) = (fun ω => Left M (plug s ω)) ∧
      (fun ω => Right M (plug (plug { s with F := F } blankΩ) ω)) = fun ω => Right M (plug s ω) := by
  refine ⟨⟨⟨h.tables.salt, h.tables.store, h.tables.made, h.tables.went⟩, fun n e => hs.empty n ?_, fun n B' e => ?_⟩,
    funext fun ω => propext (h.left hs ω), funext fun ω => propext (h.right hs ω)⟩
  · cases k : s.F.records n with
    | none => rfl
    | some B =>
      obtain ⟨C, a, -⟩ := h.grows n B k
      exact absurd (a.symm.trans e) (by simp)
  · obtain ⟨B, b, g⟩ := h.back e
    have k := hs.kept n B b
    refine ⟨?_, ?_, fun t => ?_, k.pin, ?_, fun a => ?_, fun y l a => ?_, fun p a => ?_, fun a => g.spoiled (k.opened a),
      fun a ω ω' c d j => ?_⟩
    · show F.known.isSome
      rw [h.known k.known]; exact k.known
    · rw [g.x, g.req]; exact k.parse
    · rw [g.hand, g.req]; exact k.values t
    · rw [g.req]; exact g.own
    · rw [g.req]; exact ⟨(g.spoiled' a).1, g.joined (g.spoiled' a).2⟩
    · rw [g.req]; exact ⟨g.joined (k.log y l a).1, (k.log y l a).2⟩
    · rw [g.req]; exact ⟨(k.asked p a).1, (k.asked p a).2.trans (Nat.succ_le_succ g.stage)⟩
    · rw [h.streams k.known, h.streams k.known, g.req]
      exact g.first a ω ω' ((h.left hs ω).1 c) ((h.right hs ω').1 d) j

/-- The public state after a program of the functionality. -/
def afterF (X : G.Profile) {α : Type} (z : Vault G × Tape G) (q : Prog G.Hash (Hash.Ans G) (α × G.Func)) :
    PMF (α × Vault G × Tape G) :=
  (lawWith (tape' X) (lift q) z.2).map fun r => (r.1.1, plug { z.1 with F := r.1.2 } blankΩ, r.2)

theorem afterF_blank {α : Type} (z : Vault G × Tape G) (q : Prog G.Hash (Hash.Ans G) (α × G.Func)) :
    afterF X z (blank <$> q) = afterF X z q := ext_mean fun φ => by
  simp only [afterF, lift, via_map, mean_map, mean_lawWith_map]; rfl

theorem leaves_lift {α : Type} {T : α → Prop} {q : Prog G.Hash (Hash.Ans G) α} (h : Common.Leaves T q) :
    Common.Leaves T (lift q) := by
  induction q with
  | ret a => exact h
  | draw p k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun v => ih v (h v)

theorem link_after {α : Type} {z : Vault G × Tape G} (hs : Inv X M z.1) (hl : ∃ ω, Left M (plug z.1 ω))
    (hr : ∃ ω, Right M (plug z.1 ω)) {ok : Omega G → Prop} {p p' : Omega G → PMF (α × Vault G × Tape G)}
    (q : Omega G → Prog G.Hash (Hash.Ans G) (α × G.Func))
    (h : ∀ ω ω', Left M (plug z.1 ω) → ok ω → Right M (plug z.1 ω') → blank <$> q ω = blank <$> q ω' ∧
      Common.Leaves (fun r => Follows M z.1 r.2) (q ω) ∧ p ω = afterF X z (q ω) ∧ p' ω' = afterF X z (q ω')) :
    Link X M z ok p p' := by
  refine Linked.static hl hr fun ω ω' a b c => ?_
  obtain ⟨e, l, e₁, e₂⟩ := h ω ω' a b c
  refine ⟨by rw [e₁, e₂, ← afterF_blank, e, afterF_blank], fun r k => ?_⟩
  rw [e₁] at k
  obtain ⟨t, ht, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 k
  exact (lawWith_leaves (leaves_lift l) _ t ht).keeps hs

theorem pubHost_adv (mode : Bool) (ω : Omega G) (c : G.Adv) (z : Vault G × Tape G) :
    pubHost X M mode ω (.inl (.inr c)) z = afterF X z (adversary M c (plug z.1 ω).F) := ext_mean fun φ => by
  simp only [pubHost, afterF, vault₀, mean_map, mean_lawWith_map]; rfl

/-- A call of the adversary whose answer reads nothing hidden beyond the tests. -/
theorem step_adv (c : G.Adv) (h : ∀ s, Inv X M s → ∀ ω ω', Left M (plug s ω) → Fair M (plug s ω) (.inl (.inr c)) →
    Right M (plug s ω') → blank <$> adversary M c (plug s ω).F = blank <$> adversary M c (plug s ω').F ∧
      Common.Leaves (fun r => Follows M s r.2) (adversary M c (plug s ω).F)) : Step X M (.inl (.inr c)) :=
  fun z hs hl hr => link_after hs hl hr (fun ω => adversary M c (plug z.1 ω).F) fun ω ω' a b d =>
    ⟨(h z.1 hs ω ω' a b d).1, (h z.1 hs ω ω' a b d).2, pubHost_adv .., pubHost_adv ..⟩

theorem pubHost_user (mode : Bool) (ω : Omega G) (c : G.User) (hc : ∀ i, c ≠ .draw i) (z : Vault G × Tape G) :
    pubHost X M mode ω (.inl (.inl c)) z = (lawWith (tape' X) (lift (user X c (plug z.1 ω).F)) z.2).map fun r =>
      (r.1.1, plug { z.1 with
        F := r.1.2
        pin := fun rid => (z.1.pin rid).or ((r.1.2.records rid).map fun B => (M B.req.prog).rest (r.1.2.streams B.req.prog rid)) }
        blankΩ, r.2) := ext_mean fun φ => by
  cases c with
  | draw i => exact absurd rfl (hc i)
  | _ => simp only [pubHost, vault₀, mean_map, mean_lawWith_map]; rfl

theorem leaves_of_blank {α : Type} {q q' : Prog G.Hash (Hash.Ans G) (α × G.Func)} (e : blank <$> q = blank <$> q')
    (h : Common.Leaves (fun r => ∀ n, s.F.records n = none → r.2.records n = none) q) :
    Common.Leaves (fun r => ∀ n, s.F.records n = none → r.2.records n = none) q' := by
  have key : ∀ q : Prog G.Hash (Hash.Ans G) (α × G.Func),
      Common.Leaves (fun r => ∀ n, s.F.records n = none → r.2.records n = none) (blank <$> q) ↔
      Common.Leaves (fun r => ∀ n, s.F.records n = none → r.2.records n = none) q := fun q => by
    induction q with
    | ret a => exact Iff.rfl
    | draw p k ih => exact forall_congr' ih
    | ask x k ih => exact forall_congr' ih
  rwa [← key, ← e, key]

theorem leaves_mono {α : Type} {T T' : α → Prop} (hT : ∀ a, T a → T' a) {q : Prog G.Hash (Hash.Ans G) α}
    (h : Common.Leaves T q) : Common.Leaves T' q := by
  induction q with
  | ret a => exact hT a h
  | draw p k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun v => ih v (h v)

/-- If no record is new, the pins stay. -/
theorem pubHost_user_after {z : Vault G × Tape G} (hs : Inv X M z.1) (mode : Bool) (ω : Omega G) (c : G.User)
    (hc : ∀ i, c ≠ .draw i)
    (h : Common.Leaves (fun r => ∀ n, z.1.F.records n = none → r.2.records n = none) (user X c (plug z.1 ω).F)) :
    pubHost X M mode ω (.inl (.inl c)) z = afterF X z (user X c (plug z.1 ω).F) := ext_mean fun φ => by
  rw [pubHost_user mode ω c hc, afterF, mean_map, mean_map]
  refine mean_congr _ fun r hr => ?_
  have e : (fun rid => (z.1.pin rid).or ((r.1.2.records rid).map fun B =>
      (M B.req.prog).rest (r.1.2.streams B.req.prog rid))) = z.1.pin := by
    funext n
    cases k : z.1.F.records n with
    | none => rw [lawWith_leaves (leaves_lift h) _ r hr n k]; simp
    | some B =>
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (hs.kept n B k).pin
      rw [ha]; rfl
  rw [e]

/-- The like call of an honest party, other than a draw. -/
theorem step_user (c : G.User) (hc : ∀ i, c ≠ .draw i) (h : ∀ s, Inv X M s → ∀ ω ω', Left M (plug s ω) →
    Right M (plug s ω') → blank <$> user X c (plug s ω).F = blank <$> user X c (plug s ω').F ∧
      Common.Leaves (fun r => Follows M s r.2) (user X c (plug s ω).F)) : Step X M (.inl (.inl c)) :=
  fun z hs hl hr => link_after hs hl hr (fun ω => user X c (plug z.1 ω).F) fun ω ω' a _ d =>
    have k := h z.1 hs ω ω' a d
    have l := leaves_mono (fun _ b => b.empty) k.2
    ⟨k.1, k.2, pubHost_user_after hs _ ω c hc l, pubHost_user_after hs _ ω' c hc (leaves_of_blank k.1 l)⟩

end SeedEngine.Proof.Game.Swap
