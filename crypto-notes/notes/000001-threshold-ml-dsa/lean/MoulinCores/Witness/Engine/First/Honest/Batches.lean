import MoulinCores.Witness.Engine.First.Honest.BatchesMoves
import MoulinCores.Witness.Engine.Honest.Signs

/-! # First kind: the key, three batches and the results of helpers -/
noncomputable section
namespace MoulinCores.Run.First.Honest
open Common Common.KeyOnly Finset Function Classical SeedEngine Wire.First
open SeedEngine.Setting hiding w B A E K F top deep star θ
open Run.Honest (Meet order After Between reqOf handOf Filled Stored batch closing)
namespace Batches
variable {p : Profile} {F : Frame p} {panel : p.Crew → Finset p.Party} {C' : Sets p.Party p.f} {X : F.Rules ∅ C'} {c : p.Crew} {N : Counts}
  {H : Bytes → Out} {T : (z : Wire.First.Table F.rings) → z.Val} {hash : (z : (F.setting ∅ C').Hash) → Hash.Ans _ z} {key : Key} {χ : F.Weights}
  {s : Home F ∅ C'} {f : (F.setting ∅ C').Func} {k : Program} {n m : ℕ} {g g₁ : F.Dg}

/-! ## The key -/
theorem fold_put {G : Setting} (k : G.S) (hz : ∀ i, (G.kind k).pts.Shares ((G.kind k).slot (G.lasSlot k i)) Set.univ G.f 0 0) (l : List (G.Las k))
    (t : G.Store) (h : ∀ i, t k i = none ∨ t k i = some (0, 0)) : let t' := l.foldl (fun t i => t.put k i 0 0) t
    (∀ k', k' ≠ k → t' k' = t k') ∧ (∀ i, t' k i = none ∨ t' k i = some (0, 0)) ∧ ∀ i, i ∈ l ∨ (t k i).isSome → (t' k i).isSome := by
  induction l generalizing t with
  | nil => exact ⟨fun _ _ => rfl, h, fun i hi => hi.resolve_left List.not_mem_nil⟩
  | cons i l ih =>
    have ap := Run.Honest.put_apply t k i 0 0 (zero_mem _) (hz i)
    obtain ⟨a, b, d⟩ := ih (t.put k i 0 0) fun i' => by rw [ap]; split_ifs; exacts [.inr rfl, h _]
    refine ⟨fun k' e => (a k' e).trans (Run.Honest.put_other t e ..), b, fun i' hi => d i' ?_⟩
    by_cases e : i' ∈ l
    · exact .inl e
    refine .inr ?_
    rw [ap]; split_ifs with z
    · rfl
    · by_cases e' : i' = i
      · subst e'; exact Option.isSome_iff_ne_none.2 fun x => z ⟨rfl, x⟩
      · simpa [e, e'] using hi
theorem law_puts (k) (l : List (F.Las k)) (f : (F.setting ∅ C').Func) : lawWith (Run.Honest.host X.profile X.matching hash)
    (plain H T (l.forM fun i => port (call (R := Both.Ans _) (.inl (User.store (G := F.setting ∅ C') k i 0 0))))) f =
    .pure ((), { f with store := l.foldl (fun t i => t.put k i 0 0) f.store }) := by
  induction l generalizing f with
  | nil => rfl
  | cons i l ih =>
    erw [plain_bind, plain_port, lawWith_seq, lawWith_call, PMF.pure_bind]
    exact ih _
theorem step_key (ht : KeyTest key.2.1) (hχ : Zero χ) (hT : T .tagKeys = fun _ => χ) (hf : f.store = fun _ _ => none) : ∃ t, Filled key t ∧
    step panel X N H T hash key (.inr (.key (dealt χ))) ({}, f) = .pure (some key.pub,
      { base := { desk := { book := { key := some key.pub, keyed := True } } }, more := { key := (dealt χ).named } }, { f with store := t }) := by
  obtain ⟨t, ⟨st, lo, hi⟩, e⟩ := Run.Honest.step_key (X := X) (N := N) (H := H) (T := spare F) (hash := hash) (f := f) ht hf
  have sh {R : Type} [CommRing R] (π : SeedEngine.Points p.Party R) (z) (hz : π.Slot z) : π.Shares z Set.univ p.f 0 0 := by
    have := (Proof.fills _ _ π _ hz C'.1 0 0).1
    rwa [C'.2, show π.fill z C'.1 0 0 = 0 from funext fun _ => by simp [Points.fill]] at this
  obtain ⟨a₁, a₂, a₃⟩ := fold_put (G := F.setting ∅ C') .low (fun _ => sh _ _ (F.F.isSlot _)) univ.toList t fun i => .inl (lo i)
  generalize e₁ : List.foldl _ t _ = t₁ at a₁ a₂ a₃
  obtain ⟨b₁, b₂, b₃⟩ := fold_put (G := F.setting ∅ C') .high (fun _ => sh _ _ (F.K.isSlot _)) univ.toList t₁ fun i => .inl (by rw [a₁ .high nofun, hi])
  generalize e₂ : List.foldl _ t₁ _ = t₂ at b₁ b₂ b₃
  refine ⟨t₂, ⟨⟨fun i => by rw [b₁ (.short _) nofun, a₁ (.short _) nofun]; exact st.1 i, funext fun k => funext fun i => ?_⟩, fun _ =>
    ⟨fun i => by rw [b₁ .low nofun]; exact a₃ i (.inl (mem_toList.2 (mem_univ i))), fun i => b₃ i (.inl (mem_toList.2 (mem_univ i)))⟩⟩, ?_⟩
  · by_cases z : k = .high
    · subst z; rcases b₂ i with x | x <;> simp only [Store.at, x] <;> rfl
    by_cases z' : k = .low
    · subst z'; rcases a₂ i with x | x <;> simp only [Store.at, b₁ _ z, x] <;> rfl
    · rw [← st.2]; simp only [Store.at, b₁ _ z, a₁ _ z']
  have K : tagKey (R := F.rings) C'.1 (fun _ => χ) (T .tagKeys) = fun _ => χ := funext fun j => by rw [hT]; exact ite_self _
  have zero {R : Type} [CommRing R] (π : SeedEngine.Points p.Party R) (z) : π.fill z C'.1 0 0 = 0 := funext fun _ => by simp [Points.fill]
  rw [step_turn, turn, if_neg not_false, plain_bind, show plain H T (look .tagKeys) = pure (T .tagKeys) from rfl, pure_bind, plain_bind, lawWith_seq,
    law_common (by trivial), show base X N H hash key (.inr (.key (dealt χ).named.holds (dealt χ).short)) (({} : Home F ∅ C').base, f) = _ from e,
    PMF.pure_map, PMF.pure_bind]
  simp only [Option.isSome_some, if_true, dealt, K, hχ.1, hχ.2, Pi.zero_apply, zero, plain_bind, runPorts]
  rw [lawWith_seq]
  erw [law_puts .low, PMF.pure_bind, lawWith_seq, law_puts .high, PMF.pure_bind]
  rw [← e₂, ← e₁]
  exact PMF.pure_map ..

/-! ## One batch -/
theorem first_batch (J : Joined X m) (fl : Run.Honest.Flat X) (good : X.profile.Ok X.matching) (most : 0 < F.most) (y₀ : p.Party → Pair) (h : Between c key n s.base f)
    (new : ∀ o ∈ s.base.orders, o.program ≠ k) (room : s.base.desk.book.tries + (if k = .attempts then 1 else 0) ≤ N.tries)
    (free : ∀ j ∈ p.signers c, ∀ y, (reqOf F c k ((s.base.batch g₁).getD n)).Carries y → s.base.desk.book.Free j c y ∧ y.batch < n)
    (fr : ∀ salt, f.records (hash (.name (.inl (order c k g₁ salt)))) = none) (dg : f.made g = none ∧ s.base.batch g = none)
    (zero : false = false → ∀ salt (w : p.Party → F.Index → Vec 6 Fq) (a : F.Index), k = .attempts → a.val = 0 →
      (∀ j ∈ p.signers c, w j a = image key.1.2 (y₀ j)) → let o := order c k g₁ salt; let P := o.program' (X.layout o)
      let h := handOf (C' := C') key (f.hid (hash (.name (.inl o))))
      ∀ (e : p.Party → F.Values) e', ∑ j ∈ p.signers c, P.privately j (P.own j h (w j)) (e j) () (.terms a) + P.summed h e' (.terms a) = 0)
    (calm : Calm c χ s.base.desk.book s.more) (pool : ∀ salt j, Pooled s.base.toFront j (order c k g₁ salt)) :
    Meet false (lawWith (step panel X N H T hash key) ((batch X c k n g g₁).via lift) (s, f)) fun x =>
      After X c hash key k n g g₁ (some y₀) s.base f x.1 x.2.1.base x.2.2 ∧ Calm c χ x.2.1.base.desk.book x.2.1.more ∧
      x.2.1.kept = s.kept ∧ x.2.1.helped = s.helped ∧ (∀ j m, m ≠ n + 1 → x.2.1.more.helps j m = s.more.helps j m) ∧
      ∃ salt, x.2.1.base.orders = s.base.orders ++ [order c k g₁ salt] ∧
        ∀ j ∈ F.preparers c, j ∉ p.signers c → x.2.1.more.helps j (n + 1) = some (order c k g₁ salt) := by
  have roles := J.frame.roles c
  obtain ⟨j₀, hj₀⟩ : (p.signers c).Nonempty := card_pos.1 (by have := J.profile.sizes.1; have := J.profile.sizes.2.2 c; omega)
  have in₀ := mem_toList.2 (roles.1 hj₀)
  rw [batch, via_bind]
  refine (mirror (Asks.foldlM _ (fun _ j _ => by exact ⟨lifts_draw j, fun _ => trivial⟩) _) (Inv := Quiet c χ _ _) ⟨calm, rfl, rfl⟩ (Run.Honest.meet_draws h)).seq
    fun ⟨salt, ⟨b₁, m₁, kp, hl⟩, f₁⟩ ⟨⟨a, b, d, e, hx, hd⟩, q₁, k₁, h₁⟩ => ?_
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx
  dsimp only at hd q₁ k₁ h₁ ⊢
  rw [via_bind]
  refine (mirror (Inv := Joins c hash (order c k g₁ salt) χ s.more.helps n) (s := ⟨{ s.base with salts := a }, m₁, kp, hl⟩)
    (f := { f with count := b, salt := d, stood := e })
    (Asks.foldlM _ (fun _ j hj => by exact ⟨lifts_start rfl (mem_toList.1 hj), fun _ => trivial⟩) _)
    ⟨q₁.1, pool salt, fun j hj => (hd j hj).1, fun j m _ => by rw [q₁.2.1], fun j _ z => by simp [Has, fr] at z⟩
    (Run.Honest.meet_starts (all := false) (s := { s.base with salts := a }) (f := { f with count := b, salt := d, stood := e }) J.profile most y₀
      h.keyed.1 h.sizes new (fun j => h.idle j n le_rfl) room free
      (fun j hj => ⟨(hd j hj).1, (hd j hj).2.1, (hd j hj).2.2.1, (hd j hj).2.2.2 ▸ h.known.2⟩) (fr salt))).seq
    fun ⟨rid, s₂, f₂⟩ ⟨⟨hr, w, jn⟩, q₂, k₂, h₂⟩ => ?_
  obtain rfl := hr (List.ne_nil_of_mem in₀)
  dsimp only at jn q₂ k₂ h₂ ⊢
  have os : s₂.base.orders = s.base.orders ++ [order c k g₁ salt] := by
    obtain ⟨B, os, ru, no, hs, -, lst, -⟩ := jn.home
    rw [if_pos ⟨j₀, in₀, hj₀⟩] at lst
    rw [hs]; exact lst.1
  have has (j) (hj : j ∈ F.preparers c) : Has (hash (.name (.inl (order c k g₁ salt)))) f₂ j := by
    obtain ⟨_, re, _, hf, -, -, hB, sm, -⟩ := jn.func
    obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 (sm (List.ne_nil_of_mem in₀))
    rw [hz, Option.getD_some] at hB
    simp [Has, hf, hz, hB, hj]
  refine (mirror (m := closing X c _ _ n g) (Inv := Quiet c χ _ _) ((Asks.acts lifts_engine _).bind fun _ =>
      (Asks.forM _ fun j hj => by exact ⟨lifts_collect (mem_toList.1 hj) _, fun _ => trivial⟩).bind fun _ => by trivial) ⟨q₂.calm, rfl, os⟩
    (Run.Honest.meet_rest Run.Honest.drives J fl good most y₀ h dg zero (fun j hj => ⟨(hd j hj).1, (hd j hj).2.1⟩) jn)).mono
    fun x _ ⟨af, q₃, k₃, h₃⟩ => ⟨af, q₃.1, k₃.trans (k₂.trans k₁), h₃.trans (h₂.trans h₁), fun j m hm => by rw [q₃.2.1]; exact q₂.old j m hm,
      salt, q₃.2.2, fun j hj hj' => by rw [q₃.2.1]; exact q₂.new j hj' (has j hj)⟩

/-! ## Helpers -/
theorem meet_helpers {o₀ o₁ : F.Order} {R R' : p.Party → (F.setting ∅ C').Result} (S : Finset p.Party)
    (num : o₀ ∈ s.base.orders ∧ o₁ ∈ s.base.orders ∧ s.base.number o₀ = 0 ∧ s.base.number o₁ = 1) (fresh : s.more.taken = ∅)
    (h : ∀ j ∈ S, s.more.helps j 1 = some o₀ ∧ s.more.helps j 2 = some o₁ ∧ f.stand j 1 = .passed (R j) ∧ f.stand j 2 = .passed (R' j)) :
    Meet false (lawWith (step panel X N H T hash key) (S.toList.forM fun j => do
      let _ ← ask (.inr (.collect j 1 fun _ => {})); let _ ← ask (.inr (.collect j 2 fun _ => {}))) (s, f)) fun x =>
      ∃ hl tk, x.2 = ({ s with helped := hl, more := { s.more with taken := tk } }, f) ∧
        ∀ j ∈ S, (j, 0) ∈ tk ∧ (j, 1) ∈ tk ∧ hl j 0 = some (R j) ∧ hl j 1 = some (R' j) := by
  refine (Run.Honest.Drive.forSet (Inv := fun D x => ∃ hl tk, x = (({ s with helped := hl, more := { s.more with taken := tk } } : Home F ∅ C'), f) ∧
      (∀ j ∉ D, ∀ n, (j, n) ∉ tk) ∧ ∀ j ∈ D, (j, 0) ∈ tk ∧ (j, 1) ∈ tk ∧ hl j 0 = some (R j) ∧ hl j 1 = some (R' j))
    (fun D j x _ hj hD ⟨hl, tk, hx, out, inn⟩ => ?_) ⟨s.helped, s.more.taken, rfl, by simp [fresh], by simp⟩).mono fun x _ ⟨hl, tk, a, _, b⟩ => ⟨hl, tk, a, b⟩
  subst hx
  obtain ⟨a₁, a₂, a₃, a₄⟩ := h j hj
  refine Run.Honest.Drive.det_seq (step_help (n := 0) (by simp [More.helping, a₁, num, out j hD]) a₃) ?_
  refine Run.Honest.Drive.det_seq (step_help (n := 1) (by simp [More.helping, a₂, num, out j hD]) a₄) (.ret ⟨_, _, rfl, fun l z n => ?_, fun l z => ?_⟩)
  · have ne : l ≠ j := fun e => z (e ▸ mem_insert_self ..)
    simp [ne, out l fun e => z (mem_insert_of_mem e)]
  · by_cases e : l = j
    · subst e; simp
    · simpa [e] using inn l ((mem_insert.1 z).resolve_left e)
end Batches
open Batches Run.Honest MoulinCores.Honest

theorem getsReady (good : ProgramsGood) : GetsReady := by
  intro p F panel C' X c m N H T key χ a₀ g msg ⟨J, _, pan⟩ bs hχ hT ha hN s1 s2 hk hw hc
  have good := (good p F ∅ C' X J.profile J.frame J.rules (empty_subset _)).1
  have most : 0 < F.most := ha ▸ a₀.2
  have fl : Run.Honest.Flat X := fun o => Depth.flat _ (.inr (bs o))
  have ne {i j : Fin 3} (h : i ≠ j) : g i ≠ g j := g.injective.ne h
  obtain ⟨a, y, V, pt⟩ := goodPoint p F C' X c m H key msg a₀ J ha s1 s2 hk hw hc
  obtain ⟨hash, t, ap, ht⟩ := exists_names (C' := C') c g a
  obtain ⟨st, hst, e⟩ := Batches.step_key (panel := panel) (X := X) (N := N) (H := H) (hash := hash) (f := start t) hk hχ hT rfl
  refine ⟨hash, t, show Meet false _ _ from ?_⟩
  rw [lawWith_seq, First.Honest.ask, lawWith_call, e, PMF.pure_bind]
  refine .fmap ?_
  rw [First.Honest.prepare, lawWith_seq, First.Honest.ask, lawWith_call, Batches.step_engine, Batches.base, step_fix, PMF.pure_map, PMF.pure_bind]
  dsimp only
  generalize hs : ({ base := { desk := { book := { key := some key.pub, keyed := True } } }, more := { key := (dealt χ).named } } : Home F ∅ C') = s₀
  generalize hf : ({ ({ start t with store := st } : (F.setting ∅ C').Func) with known := some _ } : (F.setting ∅ C').Func) = f₀
  have first : Between c key 0 s₀.base f₀ ∧ s₀.base.orders = [] ∧ s₀.base.desk.book.tries = 0 ∧ f₀.records = (fun _ => none) ∧ f₀.made = (fun _ => none) ∧
      f₀.hid = t ∧ s₀.base.desk.book.requests = [] ∧ s₀.base.batch = (fun _ => none) ∧ Calm c χ s₀.base.desk.book s₀.more ∧ s₀.kept = 0 := by
    subst hs hf
    exact ⟨⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩, fun _ _ _ => rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, hst⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => rfl, fun _ => ⟨.inl rfl, nofun⟩⟩, rfl⟩
  clear hs hf e
  obtain ⟨bt, q₁, q₂, q₃, q₄, t₀, q₅, q₆, c₀, k₀⟩ := first
  refine (first_batch (k := .kits) (g := g 0) (g₁ := g 0) J fl good most y bt (by simp [q₁]) (by simp [q₂])
    (fun _ _ y h => nomatch ((carries_of most).1 h).1) (fun _ => by rw [q₃]) ⟨by rw [q₄], by rw [q₆]⟩ (fun _ _ _ _ e => nomatch e) c₀ fun _ _ => nofun).seq
    fun ⟨o₀, s₁, f₁⟩ ⟨a₀', c₁, k₁, _, _, salt₀, os₀, hp₀⟩ => ?_
  dsimp only at a₀' c₁ k₁ os₀ hp₀ ⊢
  obtain ⟨_, -, -, -, -, -, -, -, re₀, -⟩ := a₀'.run
  have b₀ : s₁.base.batch (g 0) = some 0 := by rw [a₀'.kept.2.1, update_self]
  have p₀ (j) (hj : j ∈ p.signers c) : s₁.base.desk.book.status j 0 = .passed := by
    simpa only [loc, Book.pass, Book.setStatus, Book.mark, update_self] using congrArg (·.status 0) (a₀'.book.2.2.2 j hj)
  refine (first_batch (k := .nonces) (g := g 1) (g₁ := g 0) J fl good most y a₀'.between (by rw [os₀]; simp [Run.Honest.order, q₁]) (by rw [a₀'.book.2.1]; simp [q₂])
    (fun _ _ y h => nomatch ((carries_of most).1 h).1) (fun salt => (re₀ _ (ap .nonces .kits _ _ salt _ (by simp))).trans (by rw [q₃]))
    ⟨(a₀'.kept.2.2.2 _ (ne (by decide))).trans (by rw [q₄]), by rw [a₀'.kept.2.1, update_of_ne (ne (by decide)), q₆]⟩ (fun _ _ _ _ e => nomatch e) c₁
    fun _ j _ hj => ⟨0, _, b₀, by rw [a₀'.book.1, q₅]; rfl, rfl, rfl, p₀ j hj⟩).seq fun ⟨o₁, s₂, f₂⟩ ⟨a₁, c₂, k₂, _, o₂, salt₁, os₁, hp₁⟩ => ?_
  dsimp only at a₁ c₂ k₂ o₂ os₁ hp₁ ⊢
  obtain ⟨_, -, -, -, -, -, -, -, re₁, -⟩ := a₁.run
  have b₁ : s₂.base.batch (g 1) = some 1 := by rw [a₁.kept.2.1, update_self]
  refine (first_batch (k := .attempts) (g := g 2) (g₁ := g 1) J fl good most y a₁.between (by rw [os₁, os₀]; simp [Run.Honest.order, q₁])
    (by rw [a₁.book.2.1, a₀'.book.2.1]; simpa [q₂] using hN) (fun j hj y h => ?_)
    (fun salt => (re₁ _ (ap .attempts .nonces _ _ salt _ (by simp))).trans ((re₀ _ (ap .attempts .kits _ _ salt _ (by simp))).trans (by rw [q₃])))
    ⟨(a₁.kept.2.2.2 _ (ne (by decide))).trans ((a₀'.kept.2.2.2 _ (ne (by decide))).trans (by rw [q₄])),
      by rw [a₁.kept.2.1, update_of_ne (ne (by decide)), a₀'.kept.2.1, update_of_ne (ne (by decide)), q₆]⟩ (fun _ salt w a' _ ha' hw' => ?_) c₂
    fun _ _ => nofun).seq fun ⟨out, s₃, f₃⟩ ⟨a₂, c₃, k₃, _, o₃, salt₂, os₂, _⟩ => ?_
  · obtain rfl := ((carries_of most).1 h).2
    rw [b₁, Option.getD_some]
    refine ⟨⟨(congrArg (·.held (.nonce (1, 0))) (a₁.book.2.2.2 j hj)).trans ?_, _, by rw [a₁.book.1, a₀'.book.1, q₅]; rfl, rfl, nofun⟩, Nat.one_lt_two⟩
    simp [loc, Book.pass, new_nonce, show (reqOf F c .nonces _).program = .nonces from rfl]
  · obtain rfl : a' = a₀ := Fin.ext (ha'.trans ha.symm)
    dsimp only
    rw [a₁.kept.2.2.1, a₀'.kept.2.2.1, t₀, ht]; exact (pt.2.2.2.2 (fun _ => g 1) (fun _ => salt) w hw').1
  dsimp only at a₂ c₃ k₃ o₃ os₂ ⊢
  obtain ⟨ready, ⟨n₀, n₁, rq⟩, tags, hl⟩ := ready_of J ha pt ht t₀ q₅ a₀' a₁ a₂
  have : Nonempty (F.setting ∅ C').Result := ⟨⟨g 0, 0, fun _ _ => none⟩⟩
  choose! R R' hl using hl
  have os : s₃.base.orders = [order c .kits (g 0) salt₀, order c .nonces (g 0) salt₁, order c .attempts (g 1) salt₂] := by rw [os₂, os₁, os₀, q₁]; rfl
  have sub {j} (hj : j ∈ panel c \ p.signers c) : j ∈ F.preparers c ∧ j ∉ p.signers c := ⟨pan c (mem_sdiff.1 hj).1, (mem_sdiff.1 hj).2⟩
  refine (meet_helpers (o₀ := order c .kits (g 0) salt₀) (o₁ := order c .nonces (g 0) salt₁) (R := R) (R' := R') _
    ⟨by simp [os], by simp [os], by simp [Frame.Front.number, os], by simp [Frame.Front.number, os, Run.Honest.order, List.idxOf_cons]⟩ c₃.same.2.1 fun j hj =>
      ⟨(o₃ j 1 (by decide)).trans ((o₂ j 1 (by decide)).trans (hp₀ j (sub hj).1 (sub hj).2)), (o₃ j 2 (by decide)).trans (hp₁ j (sub hj).1 (sub hj).2),
        (hl j (sub hj).1).1, (hl j (sub hj).1).2.1⟩).seq fun x ⟨he, tk, hx, got⟩ => .ret ⟨V, rfl, pt.1, ?_⟩
  obtain ⟨j₀, hj₀⟩ : (p.signers c).Nonempty := card_pos.1 (by have := J.profile.sizes.1; have := J.profile.sizes.2.2 c; omega)
  have l₁ := congrArg (·.status) (a₁.book.2.2.2 j₀ hj₀)
  have l₂ := congrArg (·.status) (a₂.book.2.2.2 j₀ hj₀)
  simp only [loc, Book.pass, Book.setStatus, Book.mark, update_self] at l₁ l₂
  rw [hx]
  refine ⟨ready, ⟨c₃.same.1, fun n hn => (c₃.named n).2 ⟨j₀, ?_⟩⟩, ⟨c₃.same.2.2.1, c₃.same.2.2.2.1, c₃.same.2.2.2.2, k₃.trans (k₂.trans (k₁.trans k₀))⟩, ?_,
    ⟨⟨_, by rw [rq]; rfl, rfl, rfl, rfl⟩, _, by rw [rq]; rfl, rfl, rfl, rfl⟩, fun j hj => ?_, fun j hj =>
      ⟨(got j hj).1, (got j hj).2.1, (hl j (sub hj).1).2.2 _ (got j hj).2.2.1 (got j hj).2.2.2⟩⟩
  · interval_cases n <;> simp [l₂, l₁, p₀ j₀ hj₀]
  · have : s₃.base.batch (g 0) = some 0 := by
      rw [a₂.kept.2.1, update_of_ne (ne (by decide)), a₁.kept.2.1, update_of_ne (ne (by decide)), b₀]
    simp [desk, os, poolOf, Run.Honest.order, this]
  · obtain ⟨o, r, z, z'⟩ := tags j hj
    obtain ⟨a', h'⟩ := a₀
    obtain rfl : a' = 0 := ha
    exact ⟨funext fun v => Prod.ext (z v).1 (z v).2, by simp only [replies, Home.shown, r, Option.elim, dif_pos h', z']; rfl⟩

end MoulinCores.Run.First.Honest
