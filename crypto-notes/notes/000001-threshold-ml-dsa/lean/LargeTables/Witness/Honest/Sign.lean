import LargeTables.Witness.Honest.SignValues
import LargeTables.Witness.Honest.SignMove

/-! # Honest runs at one point: from a key to a signature -/
noncomputable section
namespace LargeTables.Witness.Honest
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting LargeTables.Run Frame Over Sim
open LargeTables.Wire (still Mine)
open LargeTables.Wire.Calm (still_hold Lv Knows apart)
open LargeTables.Signer.Honest (firstMark kit_reaches)
open MoulinTables (Item Shares fit_sampleInBall)
open MoulinCores (commitment)
variable {p : Profile} {F : Frame p} {Q Z β τ : Type} {A : Q → Type} {B : Z → Type} {H : Bytes → Out} {g : (z : Wire.Table F.rings) → z.Val}
  {k : (z : F.Table) → z.Val} {C' : Finset p.Party} {N : ℕ} {E : Ports F Q A Z β B} {h : (z : Q) → τ → PMF (A z × τ)} {dealer : Bool} {key : KeyOnly.Key}
  {ν : Shares → PMF Pair}

/-- The marks after holding the items l. -/
def marked (l : List Item) (mk : Item → Option Mark) (y : Item) : Option Mark := if y ∈ l then some (firstMark y) else mk y
theorem hold_fold {j : p.Party} {pk : Public} (l : List Item) (nd : l.Nodup) : ∀ K : Book p, K.key = some pk → K.made = Set.univ → (∀ y ∈ l, K.mark j y = none) →
    l.foldl (fun K y => still ∅ N K (.hold j y)) K = K.setMarks j (marked l (K.mark j)) := by
  induction l with
  | nil => intro K _ _ _; simp [Book.setMarks, show marked [] (K.mark j) = K.mark j from funext fun _ => by simp [marked]]
  | cons y l ih =>
    intro K a b c
    have ny := (List.nodup_cons.1 nd).1
    rw [List.foldl_cons, still_hold a ⟨by simp, b ▸ trivial, c y (by simp)⟩, ih (List.nodup_cons.1 nd).2 (K.setMarks j _) a b fun z hz => by
      simp only [Book.setMarks, update_self]; rw [update_of_ne (by rintro rfl; exact ny hz)]; exact c z (by simp [hz])]
    simp only [Book.setMarks, update_self, update_idem]
    congr 2; funext z
    by_cases e : z = y
    · subst e; simp [marked, ny]
    · simp [marked, e]
/-- The memory after all have collected a batch of items. -/
def collected (s : F.Home) (o : F.Order) (n : ℕ) (d : F.Dg) (out : p.Party → F.setting.Outs) (D : Finset p.Party) : F.Home := { s with
  runs := fun j => if j ∈ D then update (s.runs j) n none else s.runs j
  desk := { s.desk with
    book := { s.desk.book with mark := fun j => if j ∈ D then marked (o.items d) (s.desk.book.mark j) else s.desk.book.mark j }
    mine := fun j => if j ∈ D then learn (s.desk.mine j) d (out j) o else s.desk.mine j } }
theorem collect_all {s : F.Home} {o : F.Order} {n : ℕ} {d : F.Dg} {out : p.Party → F.setting.Outs} {kid} {u : τ} (hs : ∀ j, s.stage j = .stored kid)
    (hr : ∀ j, s.runs j n = some o) (hk : s.desk.book.key = some key.pub) (hm : s.desk.book.made = Set.univ) (new : ∀ j, ∀ y ∈ o.items d, s.desk.book.mark j y = none)
    (res : ∀ j, lawWith h (E.result j n) u = PMF.pure (some (d, out j), u)) :
    (fun _ => none, collected s o n d out univ, u) ∈ (lawWith (stepOn H g k C' N E h dealer key ν) (every fun j => turned β B (.collect j n)) (s, u)).support := by
  obtain ⟨r, hr', e, i⟩ := every_some (h := stepOn H g k C' N E h dealer key ν) (f := fun j => turned β B (.collect j n)) (b := fun _ => none)
    (Inv := fun D z => z = (collected s o n d out D, u)) (fun D j z hj i => by
      subst i
      refine ⟨(none, _, u), mem_turned.2 ?_, rfl, rfl⟩
      have a : (collected s o n d out D).runs j n = some o := by simp only [collected, if_neg hj, hr]
      have b : (collected s o n d out D).stage j = .stored kid := hs j
      simp only [turn, a, Option.elim_some, plain_bind, plain_port]
      refine mem_lawWith_seq.2 ⟨_, by rw [res]; exact (PMF.mem_support_pure_iff ..).2 rfl, ?_⟩
      have fold := hold_fold (N := N) (j := j) (o.items d) items_nodup (collected s o n d out D).desk.book hk hm fun y hy => by
        simp only [collected, if_neg hj, new j y hy]
      have same : collected s o n d out (@insert _ _ (@instInsert _ fun a b => propDecidable (a = b)) j D) = { collected s o n d out D with
          runs := put (G := F.setting) (collected s o n d out D).runs j n none
          desk := { (collected s o n d out D).desk with
            book := (o.items d).foldl (fun K y => still ∅ N K (.hold j y)) (collected s o n d out D).desk.book
            mine := update (collected s o n d out D).desk.mine j (learn ((collected s o n d out D).desk.mine j) d (out j) o) } } := by
        rw [fold]
        simp only [collected, Book.setMarks, Setting.put, if_neg hj]
        congr 1
        · congr 1
          · congr 1; funext l; by_cases c : l = j <;> simp [c]
          · funext l; by_cases c : l = j <;> simp [c]
        · funext l; by_cases c : l = j <;> simp [c]
      rw [b]
      cases o <;> exact mem_lawWith_pure.2 (congrArg (fun x => ((none, x), u)) same)) (u := (s, u)) (by simp [collected])
  obtain ⟨a, b⟩ := r
  obtain rfl : a = _ := e
  obtain rfl : b = _ := i
  exact hr'

/-- From a key at all holders, a batch of attempts, a batch of kits, Commit and one list can end in a valid signature on a signed message. -/
theorem partSign : PartSign := by
  intro p F X C' S Q Z β A B E K W N r H key msg most ν set gives hS hN rk hr fine hc last
  refine ⟨apart F.rings C', ⟨fun _ => rfl, fun _ _ _ _ => rfl⟩, fun k dealer kid n D t mem hD hkid ⟨s₀, keyed₀⟩ => ?_⟩
  have ok := set.frame
  let c := sampleInBall (H (commitment H key.pub.pk msg 0))
  obtain ⟨⟨b₁, h₁⟩, b₂, h₂⟩ := exists_zero ok
  obtain ⟨κ, hκ, pass⟩ := kit_reaches (p := p) Signer.verdict key (fit_sampleInBall _ hc)
    (MoulinTables.shifts _ _ fine.1 fine.2.1 fine.2.2 (fit_sampleInBall _ hc)) 0 {} True
  obtain ⟨o, u, cb, eκ⟩ := exists_kit ok (k := κ) (by
    obtain ⟨x, hx, e⟩ := (PMF.mem_support_bind_iff ..).1 hκ
    have := congrFun (congrArg (·.2.kits) ((PMF.mem_support_pure_iff ..).1 e)) 0
    simp only [update_self] at this
    exact this ▸ hx)
  have two : 2 ≤ F.most := most
  obtain ⟨a₂, law₂⟩ := W.batch (.attempts kid 2) _ (calmStart (X (.attempts kid 2)) kid t mem (m := 2) b₁ b₂) D t mem
    (by simp only [Rules.program, sketch, if_pos two]; rfl) trivial hD.1 (attempts_given ok set.sets.2 keyed₀) (chosen_starts (calm_mem b₁ b₂ ok))
  set outA := ((F.attempts kid 2).program (X (.attempts kid 2))).outs C' _ 0 with houtA
  let mem' : Memory F := fun j => update (mem j) (W.last 2) (outA j)
  obtain ⟨a₃, law₃⟩ := W.batch (.kits kid 2) _ (kitStart (X (.kits kid 2)) 2 t mem' o u cb) (insert 2 D) t mem'
    (by simp only [Rules.program, sketch, if_pos two]; rfl) trivial (by simp [kindOf, hD.2]) kits_given (chosen_starts (kit_mem cb ok))
  set outK := ((F.kits 2).program (X (.kits kid 2))).outs C' _ 0 with houtK
  refine ⟨a₂, a₃, fun aid s u₀ e₂ e₃ keyed st => ?_⟩
  obtain ⟨r₂, hr₂, good₂, g₂, st₂, res₂⟩ := law₂ aid u₀ n e₂ st
  obtain ⟨r₃, hr₃, good₃, g₃, -, res₃⟩ := law₃ aid r₂.2 (n + 1) e₃ st₂
  have d₃ : W.last 3 = W.last 2 := (Fintype.equivFin F.Dg).injective (Fin.ext ((last 3 (by decide)).trans (last 2 le_rfl).symm))
  have nm (a : F.Index) : F.name (W.last 2) a = a.val := by simp [Frame.name, last 2 le_rfl]
  simp only [kindOf, d₃] at g₂ g₃ res₂ res₃
  let s₁ := collected (started s (.attempts kid 2) (n + 1) fun _ => .stored kid) (.attempts kid 2) (n + 1) (W.last 2) outA univ
  let s₂ := collected (started s₁ (.kits kid 2) (n + 2) fun _ => .stored kid) (.kits kid 2) (n + 2) (W.last 2) outK univ
  have p₁ := batch_lifts (H := H) (g := apart F.rings C') (k := k) (C' := C') (N := N) (dealer := dealer) (key := key) (ν := ν) (s := s) (o := .attempts kid 2)
    (next := fun _ => .stored kid) (fun j => (keyed.stage.1 j).2) (fun j => by rw [(keyed.stage.1 j).1]; exact if_pos rfl) (fun _ => nofun) hr₂ good₂
    (collect_all (kid := kid) (fun _ => rfl) (fun _ => update_self ..) (by simp [started, keyed.desk]) (by simp [started, keyed.desk])
      (by simp [started, keyed.desk]) res₂)
  have p₂ := batch_lifts (H := H) (g := apart F.rings C') (k := k) (C' := C') (N := N) (dealer := dealer) (key := key) (ν := ν) (s := s₁) (o := .kits kid 2)
    (next := fun _ => .stored kid) (fun _ => rfl) (fun j => if_pos rfl) (fun _ => nofun) hr₃ good₃
    (collect_all (kid := kid) (fun _ => rfl) (fun _ => update_self ..) (by simp [s₁, collected, started, keyed.desk]) (by simp [s₁, collected, started, keyed.desk])
      (fun j y hy => by
        obtain ⟨a, -, rfl⟩ := mem_kits.1 hy
        simp [s₁, collected, started, keyed.desk, marked, mem_attempts]) res₃)
  let V : Vault p := { kits := fun _ => κ, coins := fun _ => F.enc.symm 1 }
  let i₀ : F.Index := ⟨0, by omega⟩
  let mk := marked ((Order.kits kid 2 : F.Order).items (W.last 2)) (marked ((Order.attempts kid 2 : F.Order).items (W.last 2)) fun _ => none)
  have mine (j) : s₂.desk.mine j = learn (learn { key := Wire.keyPoints C' key.2 (fun _ => {}) j } (W.last 2) (outA j) (.attempts kid 2)) (W.last 2) (outK j)
      (.kits kid 2) := by simp [s₂, s₁, collected, started, keyed.desk]
  have knows : Knows ∅ C' key True V s₂.desk.mine {y | y = .attempt 0 ∨ ∃ a < 2, y = .coin a ∨ y = .kit a} := by
    refine ⟨fun j _ => by rw [mine, learn_key, learn_key], ?_⟩
    rintro _ (rfl | ⟨a, ha, rfl | rfl⟩)
    · obtain ⟨⟨v, v₁, v₂⟩, x⟩ := calm_points (L := X (.attempts kid 2)) ok set.sets.2 keyed₀ h₁ h₂ (a := i₀) two_pos
      refine ⟨placesOf i₀, v, 1, v₁, fun _ => rfl, fun j _ => ?_⟩
      have e₁ : (s₂.desk.mine j).places 0 = some (placesOf i₀) := by rw [mine, ← show F.name (W.last 2) i₀ = 0 from nm i₀]; exact learn_places (kid := kid) (n := 2) _ (outA j) i₀
      have e₂ : (s₂.desk.mine j).attempt 0 = attemptOf (outA j) i₀ := by rw [mine, ← show F.name (W.last 2) i₀ = 0 from nm i₀]; exact learn_attempt (kid := kid) (n := 2) _ (outA j) i₀
      rw [e₁, e₂]
      exact ⟨rfl, v₂ j, (x j).1, (x j).2.1⟩
    · intro j _
      let i : F.Index := ⟨a, lt_of_lt_of_le ha two⟩
      rw [mine, ← show F.name (W.last 2) i = a from nm i]
      refine (learn_coin (kid := kid) (n := 2) _ (outA j) i).trans (((calm_points (L := X (.attempts kid 2)) ok set.sets.2 keyed₀ h₁ h₂ (a := i) ha).2 j).2.2.trans ?_)
      exact congrArg (F.ptsK.fill _ C' · 0 j) (F.enc.apply_symm_apply 1).symm
    · let i : F.Index := ⟨a, lt_of_lt_of_le ha two⟩
      obtain ⟨rho, x, y⟩ := kit_points (L := X (.kits kid 2)) (t := t) (mem := mem') (C' := C') o u cb ok (a := i) ha eκ
      refine ⟨_, rho, 0, x, fun j _ => ?_⟩
      rw [mine, ← show F.name (W.last 2) i = a from nm i, learn_lane, learn_kit]
      exact ⟨rfl, y j⟩
  have lv : Lv ∅ C' key True Set.univ _ mk 0 ∅ 0 ({}, { desk := s₂.desk, vault := V, shared := True }) :=
    ⟨rfl, ⟨by simp [s₂, s₁, collected, started, keyed.desk], fun j _ => by simp [s₂, s₁, collected, started, keyed.desk, mk],
      by simp [s₂, s₁, collected, started, keyed.desk], by simp [s₂, s₁, collected, started, keyed.desk], by simp [s₂, s₁, collected, started, keyed.desk],
      by simp [s₂, s₁, collected, started, keyed.desk]⟩, by simp [s₂, s₁, collected, started, keyed.desk], trivial, fun _ _ => rfl,
      by simp [s₂, s₁, collected, started, keyed.desk], knows, fun _ x => absurd trivial x⟩
  have e₀ : 0 = F.name (W.last 2) i₀ := (nm i₀).symm
  have m₁ : mk (.attempt 0) = some .waits := (if_neg (by simp [mem_kits])).trans (if_pos (mem_attempts.2 ⟨i₀, two_pos, .inl (congrArg _ e₀)⟩))
  have m₂ : mk (.kit 0) = some .free := if_pos (mem_kits.2 ⟨i₀, two_pos, congrArg _ e₀⟩)
  have m₃ : mk (.coin 0) = some .free := (if_neg (by simp [mem_kits])).trans (if_pos (mem_attempts.2 ⟨i₀, two_pos, .inr (congrArg _ e₀)⟩))
  obtain ⟨z, hz, y, hy, val, sg, kz⟩ := closes (H := H) (msg := msg) gives set.profile ok.messages set.sets.2 hS hN rk hr fine hc lv (fun a ha => .inr ⟨a, ha, .inl rfl⟩)
    (fun a ha => .inr ⟨a, ha, .inr rfl⟩) (.inl rfl) m₁ m₂ m₃ rfl (pass.2 trivial) fun j => by
      show ((s₂.desk.mine j).attempt 0).x₁ = 0 ∧ ((s₂.desk.mine j).attempt 0).x₂ = 0
      rw [mine, e₀, show ∀ m : Mine F.rings, (learn m (W.last 2) (outK j) (.kits kid 2)).attempt = m.attempt from fun _ => rfl, learn_attempt]
      exact calm_zero (L := X (.attempts kid 2)) ok h₁ h₂ (a := i₀) two_pos j
  refine ⟨(z.1, { s₂ with desk := z.2.desk }, r₃.2), mem_lawWith_seq.2 ⟨_, p₁, mem_lawWith_seq.2 ⟨_, p₂, ?_⟩⟩, y, hy, val, sg, kz, keyed.stage.2, fun _ => ⟨rfl, rfl⟩⟩
  simp only [g₂, g₃, nm]
  exact moves_lift (closing_moves ..) _ s₂ _ rfl lv.level.key z hz

end LargeTables.Witness.Honest
