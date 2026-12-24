import MoulinCores.Witness.Engine.Signs.FirstBeforeBatch
import MoulinCores.Witness.Engine.Signs.Common
import MoulinCores.Witness.Engine.First.Honest.Batches

/-! # First kind: the set-up, the key, three batches and the results of helpers -/
noncomputable section
namespace MoulinCores.Run.Signs.First
open Common Common.KeyOnly Finset Function Classical SeedEngine Run.First Wired
open SeedEngine.Setting hiding w B A E K F top deep star θ
open SeedEngine.Specified.Witness (typed values parties')
open SeedEngine.Keyed.Proof (dressed)
open Run.Honest (Meet order reqOf JoinedOn ReadsBack keyStore handOf)
open Run.First.Honest (dealt Zero)
open Run.First.Honest.Batches (spare fold_put)
open MoulinCores.Honest (split_toList Pass loc)
open Frame.Supply (Port Post)
variable {p : Profile} {F : Frame p} {panel : p.Crew → Finset p.Party} {C' : Sets p.Party p.f} {K : F.Supply ∅ C'} {X : F.Rules ∅ C'} {c : p.Crew} {B : Type}
  {RB : B → Type} {chance : Prog (K.Port B) (Port.Ans RB) Prop → ℝ} {pre : Prog B RB Unit} {run : K.setup.H → K.setup.Id} {h : (z : K.hash.Raw) → K.hash.Ans z}
  {val : K.streams.short.Streams} {Z : Hosted K X chance pre run h val} {ps : (z : K.Post B) → Prog (K.Port B) (Port.Ans RB) (z.port.Ans RB)}
  {ν : Vec 5 Short → PMF Pair} {N : Counts} {H : Bytes → Out} {T : (z : Wire.First.Table F.rings) → z.Val} {key : Key} {M : Type}
  {write : ℕ → (F.setting ∅ C').Msg → F.Str} {wrap : (F.setting ∅ C').Program → p.Party → ℕ → (F.setting ∅ C').Msg → F.Str} {lead : p.Party}
  {back : Program → (x : F.Spot) → (b : F.Bundle) → (F.carrier b).T → (F.kind x.sort).V} {χ : F.Weights} {k : Program} {n : ℕ} {g rid : F.Dg}
  {st : (F.setting ∅ C').Store} {a : F.Sources × F.Values} {a₀ : F.Index}

theorem Follows.forM {ι Z β σ : Type} {Y : Z → Type} {G S get} {I : σ → M → σ → Prop} {f : ι → F.Player Z β Y Unit} (l : List ι)
    (a : ∀ j ∈ l, Follows (C' := C') G S get I I (f j)) : Follows G S get I I (l.forM f) := by
  induction l with
  | nil => exact .pure _
  | cons j l ih => exact (a j (by simp)).bind fun _ => ih fun i hi => a i (by simp [hi])
theorem passed_like {res x x'} (e : Passed X c st k n g rid res x) (l : Like x x') : Passed X c st k n g rid res x' := by
  have := Tidy.dress e.1.1 l
  obtain ⟨_, _, rfl⟩ := l
  exact ⟨⟨this, e.1.2⟩, e.2⟩
theorem shut_like {y₀ s out s' x x'} (e : Shut X c key st k n g rid a a₀ y₀ s out s' x) (l : Like x x') : Shut X c key st k n g rid a a₀ y₀ s out s' x' := by
  obtain ⟨w, z, res, r₁, r₂, r₃⟩ := e.run
  have := passed_like r₂ l
  obtain ⟨_, _, rfl⟩ := l
  exact ⟨{ e.before with sound := this.1 }, e.took, e.kept, w, z, res, r₁, this, r₃⟩
theorem shape_prog {m} (J : Joined X m) (most : 0 < F.most) : (prog X c k g).Shape X.profile :=
  ((programsGood p F ∅ C' X J.profile J.frame J.rules (empty_subset _)).1.good (.inl (order c k g fun _ => g)) _ (if_pos most)).1.shape

variable {S get set pool Keep W} (O : Over panel Z ps ν N H T key (M := M) S get set pool Keep W)
include O
/-- One batch. -/
theorem Over.batch (parts : Parts) {m'} (hp : Passing K ps) (J : Joined X m') (ha : a₀.val = 0)
    (lay : ∀ ν, X.layout (order c k g ν) = X.layout (order c k g fun _ => g)) (sg : Strings K X write wrap) (bk : ReadsBack X c write lead back)
    (sk : Stock key st) (sv : Serves K X c k g rid a h val) : ∃ bare : p.Party → Vec 6 Fq, ∀ m x, Waiting X c key st n (get m).base x →
    Room c k n g rid N (get m).base → Calm c χ (get m) → Keep m → (∀ salt j, Pooled (get m).base.toFront j (order c k g salt)) →
    ∀ y₀ : p.Party → Pair, (k = .attempts → ∀ j ∈ p.signers c, y₀ j ∈ (ν ((get m).base.share j (p.signers c) (((get m).base.batch g).getD n, 0))).support ∧
      ¬ Frame.Order.Void (bare j + Common.image key.1.2 (y₀ j))) →
    Meet false (lawWith S ((batch K X c write wrap lead back k n g).via (lift _ _)) (m, Z.at' x)) fun r => ∃ x', r.2.2 = Z.at' x' ∧
      Shut X c key st k n g rid a a₀ y₀ (get m).base r.1 (get r.2.1).base x' ∧ Calm c χ (get r.2.1) ∧ Keep r.2.1 ∧ (get r.2.1).helped = (get m).helped ∧
      (get r.2.1).more.taken = (get m).more.taken ∧ (∃ salt, (get r.2.1).base.orders = (get m).base.orders ++ [order c k g salt] ∧
        ∀ j ∈ F.preparers c, j ∉ p.signers c → (get r.2.1).more.helps j (n + 1) = some (order c k g salt)) ∧
      (∀ l b, b ≠ n → pool r.2.1 l b = pool m l b) ∧ (W → ∀ j ∈ p.signers c, pool r.2.1 j n = poolAt h val (prog X c k g) rid j) := by
  obtain ⟨bare, all⟩ := parts p F C' K X c B RB write wrap lead back chance pre run h val Z ps ν N H (spare F) key st k n g rid a a₀ m' hp J ha lay sg bk sk sv
  refine ⟨bare, fun m x wt rm cm kp pl y₀ hy => ?_⟩
  obtain ⟨dr, rest⟩ := all _ x wt rm
  obtain ⟨sta, sen, tak, -⟩ := rest y₀ hy
  have most : 0 < F.most := ha ▸ a₀.2
  have roles := J.frame.roles c
  obtain ⟨j₀, hj₀⟩ : (p.signers c).Nonempty := card_pos.1 (by have := J.profile.sizes.1; have := J.profile.sizes.2.2 c; omega)
  rw [Signs.batch, via_bind]
  refine ((Follows.foldlM (R := fun _ => _) _ [] (fun _ _ _ _ _ => (O.quiet (c := c) (χ := χ) (m₀ := m) rfl).map _) _).meet ⟨rfl, ⟨cm, kp, rfl, rfl, rfl⟩, rfl⟩
    (dr false)).seq fun ⟨salt, m₁, u₁⟩ ⟨v, ⟨b, x₁, e, dn⟩, e', i₁, h₁⟩ => ?_
  obtain ⟨e₁, rfl⟩ := Prod.mk.inj e
  dsimp only at e' e₁ dn i₁ h₁ ⊢
  subst e'
  rw [via_bind]
  refine ((Follows.foldlM (R := Joins X c Z get pool Keep χ k n g st m salt) _ [] (fun _ _ _ _ e => (O.start J most sk (split_toList e).1
    (split_toList e).2.1).map _) _).meet ⟨rfl, i₁, fun j => e₁ ▸ pl salt j, fun j hj => e₁ ▸ (dn.2 j hj).1, fun _ _ _ => by rw [h₁], nofun, x₁, rfl, dn.1.1,
      fun j hj _ => (dn.2 j hj).2.2⟩ (e₁ ▸ sta salt b x₁ dn)).seq fun ⟨t, m₂, u₂⟩ ⟨v, ⟨w, x₂, e, sd, jn⟩, e', i₂, _, _, _, new, _⟩ => ?_
  dsimp only at e e' sd jn i₂ new ⊢
  subst e e'
  rw [e₁] at jn
  obtain ⟨B', os, ru, no, hs, same, lst, lo, rn⟩ := id jn
  rw [if_pos ⟨j₀, mem_toList.2 (roles.1 hj₀), hj₀⟩] at lst
  rw [via_bind]
  refine ((Follows.via (O.toPost (c := c) (χ := χ) (m₀ := m)) _).meet ⟨rfl, i₂, rfl⟩ (sen false salt w t _ x₂ sd fun hk j hj =>
    ((rn j (mem_toList.2 (roles.1 hj)) hj).2 hk a₀ ha).1)).seq fun ⟨out, m₃, u₃⟩ ⟨v, ⟨x₃, z, res, e, dg, ran, pa⟩, e', i₃, h₃⟩ => ?_
  obtain ⟨e₃, rfl⟩ := Prod.mk.inj e
  dsimp only at e' e₃ dg ran i₃ h₃ ⊢
  subst e'
  rw [via_bind]
  refine ((Follows.forM _ fun j hj => (O.take (χ := χ) (m₀ := m₃) (shape_prog J most) pa (mem_toList.1 hj) (roles.1 (mem_toList.1 hj))).bind fun _ => .pure _).meet
    ⟨rfl, ⟨x₃, rfl, Tidy.like pa.1.1⟩, i₃.1, i₃.2.1, rfl, rfl, rfl, ⟨fun j hj => by rw [e₃, hs]; exact (rn j (mem_toList.2 (roles.1 hj)) hj).1, rfl⟩, fun _ _ _ => rfl,
      fun _ j hj q => ?_⟩ (tak false salt b w _ x₃ out.2 z res (fun j hj => (dn.2 j hj).1) (e₃.symm ▸ jn) ran pa)).seq
    fun ⟨_, m₄, u₄⟩ ⟨v, ⟨_, sh⟩, _, ⟨x₄, e, lk⟩, cm₄, kp₄, a₁, a₂, a₃, ⟨_, a₄⟩, pf, pv⟩ => .ret ⟨x₄, e, ?_, cm₄, kp₄, a₁.trans i₃.2.2.1, a₂.trans i₃.2.2.2.1, ?_,
      fun l b z => (pf l b z).trans (by rw [i₃.2.2.2.2]), fun q j hj => pv q j hj ?_⟩
  · have := congrArg (·.status n) ((lo j).trans (if_pos ⟨mem_toList.2 (roles.1 hj), hj⟩))
    rw [e₃, hs] at q
    simp only [loc, Book.setStatus, update_self] at this
    exact nomatch this.symm.trans q
  · rw [show out = (rid, out.2) from Prod.ext dg rfl]; exact shut_like sh lk
  · exact ⟨salt, by rw [a₄, e₃, hs]; exact lst.1, fun j hj hj' => by rw [a₃, h₃]; exact new j (mem_toList.2 hj) hj'⟩
  · simpa only [loc, Book.pass, Book.setStatus, Book.mark, update_self] using congrArg (·.status n) (sh.took.2.2.2 j hj)

/-- The helpers take their results. -/
theorem Over.helps {res x m o} (sh : (prog X c k g).Shape X.profile) (pa : Passed X c st k n g rid res x) (pan : panel c ⊆ F.preparers c)
    (num : o ∈ (get m).base.orders ∧ (get m).base.number o = n) (hp : ∀ j ∈ panel c \ p.signers c, (get m).more.helps j (n + 1) = some o ∧ (j, n) ∉ (get m).more.taken)
    (kp : Keep m) : Meet false (lawWith S (helps panel c K n) (m, Z.at' x)) fun r => ∃ x' hl tk, r.2.2 = Z.at' x' ∧ Like x x' ∧
      get r.2.1 = { get m with helped := hl, more := { (get m).more with taken := tk } } ∧ Keep r.2.1 ∧
      (∀ j ∈ panel c \ p.signers c, (j, n) ∈ tk ∧ hl j n = some (res j) ∧ (W → pool r.2.1 j n = poolAt h val (prog X c k g) rid j)) ∧
      ∀ j b, ¬ (j ∈ panel c \ p.signers c ∧ b = n) → ((j, b) ∈ tk ↔ (j, b) ∈ (get m).more.taken) ∧ hl j b = (get m).helped j b ∧ pool r.2.1 j b = pool m j b := by
  rw [First.helps]
  refine Run.Honest.Drive.forSet (Inv := fun D (r : M × Z.σ) => ∃ x' hl tk, r.2 = Z.at' x' ∧ Like x x' ∧
      get r.1 = { get m with helped := hl, more := { (get m).more with taken := tk } } ∧ Keep r.1 ∧
      (∀ j ∈ D, (j, n) ∈ tk ∧ hl j n = some (res j) ∧ (W → pool r.1 j n = poolAt h val (prog X c k g) rid j)) ∧
      ∀ j b, ¬ (j ∈ D ∧ b = n) → ((j, b) ∈ tk ↔ (j, b) ∈ (get m).more.taken) ∧ hl j b = (get m).helped j b ∧ pool r.1 j b = pool m j b)
    (fun D j ⟨m₁, u⟩ _ hj hD ⟨x', hl, tk, e, lk, gm, kp, inn, out⟩ => ?_) ⟨x, _, _, rfl, Tidy.like pa.1.1, rfl, kp, nofun, fun _ _ _ => ⟨Iff.rfl, rfl, rfl⟩⟩
  dsimp only at e gm kp inn out
  subst e
  have pa' := passed_like pa lk
  have hj' := pan (mem_sdiff.1 hj).1
  have hh : (get m₁).more.helping (get m₁).base.toFront j (n + 1) = some n := by
    have := (out j n fun z => hD z.1).1
    simp only [gm, More.helping, (hp j hj).1, Option.bind_some, num.2, this]
    exact if_pos ⟨num.1, (hp j hj).2⟩
  obtain ⟨m', x'', mem, lk', gm', kp', f₁, f₂⟩ := O.collect j (n + 1) m₁ x' True _ _ rid (res j) pa'.1.1 sh (pa'.2 j hj').2.1 (pa'.2 j hj').2.2
    (step_help hh ((law_result Z ps pa'.1.1 j (n + 1)).trans (by rw [(pa'.2 j hj').2.1]; rfl)))
  rw [hh, Option.some_or, Option.getD_some] at f₁ f₂
  refine Meet.seq (Φ := fun r => r = (True, m', Z.at' x'')) ⟨_, mem_lift mem, rfl⟩ fun r e => ?_
  subst e
  refine .ret ⟨x'', _, _, rfl, lk.trans lk', by rw [gm', gm], kp' kp, fun l z => ?_, fun l b z => ?_⟩
  · by_cases e : l = j
    · subst e; exact ⟨Set.mem_insert .., by simp, fun w => f₂ w trivial⟩
    · obtain ⟨a₁, a₂, a₃⟩ := inn l ((mem_insert.1 z).resolve_left e)
      exact ⟨Set.mem_insert_of_mem _ a₁, by simpa [e] using a₂, fun w => (f₁ l n fun q => e q.2.1).trans (a₃ w)⟩
  · have ne : ¬ (l = j ∧ b = n) := fun q => z ⟨q.1 ▸ mem_insert_self .., q.2⟩
    obtain ⟨a₁, a₂, a₃⟩ := out l b fun q => z ⟨mem_insert_of_mem q.1, q.2⟩
    refine ⟨by simpa [ne] using a₁, ?_, (f₁ l b fun q => ne q.2).trans a₃⟩
    by_cases e : l = j
    · subst e; simpa [show b ≠ n from fun q => ne ⟨rfl, q⟩] using a₂
    · simpa [e] using a₂

omit O in
/-- The move for the key stores zero tag keys. -/
theorem step_key (ht : KeyTest key.2.1) (hχ : Zero χ) (hT : T .tagKeys = fun _ => χ) : ∃ t, Stock key t ∧
    step panel ν N H T (portsOf K ps) Z.host key (.inr (.key (dealt χ))) ({}, Z.at' Z.start) = .pure (some key.pub,
      { base := { desk := { book := { key := some key.pub, keyed := True } } }, more := { key := (dealt χ).named } }, Z.at' { Z.start with store := t }) := by
  have sh {R : Type} [CommRing R] (π : SeedEngine.Points p.Party R) (z) (hz : π.Slot z) : π.Shares z Set.univ p.f 0 0 := by
    have := (Proof.fills _ _ π _ hz C'.1 0 0).1
    rwa [C'.2, show π.fill z C'.1 0 0 = 0 from funext fun _ => by simp [Points.fill]] at this
  obtain ⟨a₁, a₂, a₃⟩ := fold_put (G := F.setting ∅ C') .low (fun _ => sh _ _ (F.F.isSlot _)) univ.toList (keyStore F C' key) fun i => .inl rfl
  generalize e₁ : List.foldl _ (keyStore F C' key) _ = t₁ at a₁ a₂ a₃
  obtain ⟨b₁, b₂, b₃⟩ := fold_put (G := F.setting ∅ C') .high (fun _ => sh _ _ (F.K.isSlot _)) univ.toList t₁ fun i => .inl (by rw [a₁ .high nofun]; rfl)
  generalize e₂ : List.foldl _ t₁ _ = t₂ at b₁ b₂ b₃
  refine ⟨t₂, ⟨⟨⟨fun i => by rw [b₁ (.short _) nofun, a₁ (.short _) nofun]; rfl, funext fun k => funext fun i => ?_⟩, fun _ =>
    ⟨fun i => by rw [b₁ .low nofun]; exact a₃ i (.inl (mem_toList.2 (mem_univ i))), fun i => b₃ i (.inl (mem_toList.2 (mem_univ i)))⟩⟩, fun k i v y e => ?_⟩, ?_⟩
  · cases k with
    | high => rcases b₂ i with x | x <;> simp only [Store.at, x] <;> rfl
    | low => rcases a₂ i with x | x <;> simp only [Store.at, b₁ .low nofun, x] <;> rfl
    | short n => simp only [Store.at, b₁ (.short n) nofun, a₁ (.short n) nofun, keyStore, Run.Honest.lasOf, handOf]; split_ifs <;> rfl
    | _ => exact i.elim
  · cases k with
    | high => rcases b₂ i with x | x <;> rw [x] at e <;> cases e; exact ⟨trivial, sh _ _ (F.K.isSlot _)⟩
    | low => rw [b₁ .low nofun] at e; rcases a₂ i with x | x <;> rw [x] at e <;> cases e; exact ⟨trivial, sh _ _ (F.F.isSlot _)⟩
    | short n =>
      rw [b₁ (.short n) nofun, a₁ (.short n) nofun] at e
      simp only [keyStore] at e
      split_ifs at e
      cases e
      exact ⟨⟨_, rfl⟩, Run.Honest.shares_fill _ _⟩
    | _ => exact i.elim
  have K' : Wire.First.tagKey (R := F.rings) C'.1 (fun _ => χ) (T .tagKeys) = fun _ => χ := funext fun j => by rw [hT]; exact ite_self _
  have zero {R : Type} [CommRing R] (π : SeedEngine.Points p.Party R) (z) : π.fill z C'.1 0 0 = 0 := funext fun _ => by simp [Points.fill]
  have puts (k : Frame.Sort') (l : List (F.Las k)) : plain H T (l.forM fun i => port (K.run (B := B) (RB := RB) (.store k i 0 0))) = l.forM fun i => K.run (.store k i 0 0) := by
    induction l with
    | nil => rfl
    | cons i l ih => erw [plain_bind, plain_port]; exact congrArg _ (funext fun _ => ih)
  rw [step_turn, turn, if_neg not_false, plain_bind, show plain H T (Wire.First.look .tagKeys) = pure (T .tagKeys) from rfl, pure_bind, plain_bind, lawWith_seq,
    law_common (by trivial), show base ν N H key (portsOf K ps) Z.host (.inr (.key (dealt χ).named.holds (dealt χ).short)) (({} : Home F ∅ C').base, _) = _ from
      key_step Z ht, PMF.pure_map, PMF.pure_bind]
  simp only [Option.isSome_some, if_true, dealt, K', hχ.1, hχ.2, Pi.zero_apply, zero, plain_bind, portsOf, Supplied.ports]
  rw [lawWith_seq]
  erw [puts .low, law_stores Z (fun _ => .low) id (fun _ => 0) (fun _ => 0) _ _ (by exact ⟨{ Z.inv.1 with }, rfl⟩), PMF.pure_bind, lawWith_seq, puts .high,
    law_stores Z (fun _ => .high) id (fun _ => 0) (fun _ => 0) _ _ (by exact ⟨{ Z.inv.1 with }, rfl⟩), PMF.pure_bind]
  rw [← e₂, ← e₁]
  exact PMF.pure_map ..

omit O in
theorem tags_zero {y₀ s out s' x} (ha : a₀.val = 0) (z : a.2 = 0) (sub : p.signers c ⊆ F.preparers c) (e : Shut X c key st .attempts 2 g rid a a₀ y₀ s out s'.base x) :
    ∀ j ∈ p.signers c, Home.masks s' j (2, 0) = 0 ∧ replies (s'.shown j 2) 0 j = 0 := fun j hj => by
  obtain ⟨w, zs, res, ran, -, r⟩ := e.run
  obtain ⟨-, sw, -, mk⟩ := ran.results j (sub hj)
  obtain ⟨a', h'⟩ := a₀
  obtain rfl : a' = 0 := ha
  have t (x) : tot (handOf (C' := C') key a).t (·.2 x) = 0 := sum_eq_zero fun U _ => by simp only [handOf, pick, apply_ite Prod.snd, z, ite_self]; rfl
  refine ⟨funext fun v => Prod.ext ?_ ?_, ?_⟩
  · simp only [Home.masks, Frame.Home.point, dif_pos h', (r j hj).1, Option.bind_some]; exact (mk z (⟨0, h'⟩, v)).1
  · simp only [Home.masks, Frame.Home.point, dif_pos h', (r j hj).1, Option.bind_some]; exact (mk z (⟨0, h'⟩, v)).2
  simp only [replies, Home.shown, (r j hj).1, Option.elim, dif_pos h', sw]
  by_cases q : (order (F := F) c .attempts g fun _ => g).Tags ⟨0, h'⟩ j
  · have l := ran.loose _ _ _ _ (role_tagLow q)
    have l' := ran.loose _ _ _ _ (role_tagTop q)
    rw [prog, truth_tagLow (hx := q), t] at l
    rw [prog, truth_tagTop (hx := q), t] at l'
    simp only [Program.showing, prog, role_tagLow q, role_tagTop q, if_true, Option.getD_some, l, l']
    simp [handOf]
  · simp only [Program.showing, prog, role_idle (x := .tagLow ⟨0, h'⟩ j) q, role_idle (x := .tagTop ⟨0, h'⟩ j) q, Program.pub]; rfl
omit O in
theorem pool_zero (sv : Serves K X c k g rid a h val) (z : a.1.pool = 0) (j : p.Party) :
    poolAt h val (prog X c k g) rid j = fun U => if j ∈ U.1 then none else some (if U = C' then 0 else 0) := funext fun U => by
  show Option.map _ (ite _ _ _) = _
  split_ifs with q q'
  exacts [rfl, by dsimp only; rw [sv.src, if_pos q', Option.map_some, z], by dsimp only; rw [sv.src, if_neg q']; rfl]

omit O in
/-- **Up to the message.** Functions and a host exist under which the memory gets ready, for values on which all tests pass. -/
theorem ready (ch : Chooses) (parts : Parts) (point : Point) {z d τ msg} (fit : Fits K X c write wrap lead back z N d a₀ τ run) (tg : Tagged panel X z.k)
    (hχ : Zero χ) (ground : Grounded K X chance pre run) (g : F.Dg) (gk : size key.2.1 ≤ 4 ∧ size key.2.2 ≤ 4 ∧ KeyTest key.2.1)
    (hc : Admitted (sampleInBall (H (commitment H key.pub.pk msg 0)))) : ∃ h val, ∃ Z : Hosted K X chance pre run h val,
    ∀ ps T (M : Type) S get set pool Keep W, Passing K ps → T .tagKeys = (fun _ => χ) → Over panel Z ps d.draw N H T key (M := M) S get set pool Keep W →
    ∀ m, get m = {} → Keep m → Meet false (lawWith S (before panel c K X write wrap lead back χ pre run g) (m, Z.first)) fun r => ∃ e x V hd,
      r.1 = some (key.pub, e) ∧ r.2.2 = Z.at' x ∧ Ready panel c key χ hd (get r.2.1) V (leadOf a₀ e) ∧ Pass H key msg V ∧ Keep r.2.1 ∧
      (∃ dg : ℕ → F.Dg, (∀ j ∈ p.signers c, ∀ n < 3, ((get r.2.1).base.results j n).map (·.digest) = some (dg n)) ∧
        ∀ j ∈ panel c \ p.signers c, ∀ n < 2, ((get r.2.1).helped j n).map (·.digest) = some (dg n)) ∧
      (W → ∀ j ∈ panel c, pool r.2.1 j 0 = fun U => if j ∈ U.1 then none else some (if U = C' then 0 else 0)) := by
  obtain ⟨val, sd, hosts⟩ := ground
  obtain ⟨a, az, pt⟩ := point p F C' X c N d z.k H key msg a₀ fit.serve fit.joined fit.room.1 fit.wide gk.1 gk.2.1 gk.2.2 hc
  obtain ⟨rid, h, v₀, v₁, v₂⟩ := chosen ch fit sd g a
  obtain ⟨Z⟩ := hosts h
  refine ⟨h, val, Z, fun ps T M S get set pool Keep W hp hT O m gm kp => ?_⟩
  have J := fit.joined
  have most : 0 < F.most := fit.room.1 ▸ a₀.2
  have roles := J.frame.roles c
  obtain ⟨st, sk, ek⟩ := step_key (panel := panel) (Z := Z) (ps := ps) (ν := d.draw) (N := N) (H := H) gk.2.2 hχ hT
  have free : ∀ m u u', (u' = u ∧ get m = {} ∧ Keep m) → ∀ z, ∀ r ∈ (base d.draw N H key (portsOf K ps) Z.host (.inr (.engine z)) ((get m).base, u)).support,
      ∃ m' v, (v = r.2.2 ∧ get m' = {} ∧ Keep m') ∧ (get m').base = r.2.1 ∧ (r.1, m', v) ∈ (lawWith S (lift _ _ (.inr (.engine z))) (m, u')).support := by
    rintro m u _ ⟨rfl, i, i'⟩ z r hr
    have e := O.sets m { get m with base := r.2.1 }
    refine ⟨_, _, ⟨rfl, by rw [e.1, base_engine hr, i], e.2.2 i'⟩, by rw [e.1], mem_lift ?_⟩
    rw [O.moves _ rfl, step_engine, PMF.map_comp]; exact (PMF.mem_support_map_iff ..).2 ⟨r, hr, rfl⟩
  refine ((Follows.via (I := fun u m u' => u' = u ∧ get m = {} ∧ Keep m) (fun z => .call fun m u u' i => free m u u' i z) _).meet (Φ := fun r => r.2.2 = Z.at' Z.start)
    ⟨rfl, gm, kp⟩ ⟨_, setUp_ends Z hp _, rfl⟩).seq fun ⟨_, m₁, u₁⟩ ⟨v, e, e', g₁, k₁⟩ => ?_
  dsimp only at e e' g₁ k₁ ⊢
  subst e e'
  rw [lawWith_seq, ask, lawWith_call, O.moves _ rfl, g₁, ek, PMF.pure_map, PMF.pure_bind]
  dsimp only
  obtain ⟨g₀, -, k₀⟩ := O.sets m₁ { base := { desk := { book := { key := some key.pub, keyed := True } } }, more := { key := (dealt χ).named } }
  generalize set m₁ _ = m₀ at g₀ k₀ ⊢
  have q : (get m₀).base.orders = [] ∧ (get m₀).base.desk.book.tries = 0 ∧ (get m₀).base.desk.book.requests = [] ∧ (get m₀).base.batch = fun _ => none := by
    rw [g₀]; exact ⟨rfl, rfl, rfl, rfl⟩
  have sub {j} (hj : j ∈ panel c \ p.signers c) : j ∈ F.preparers c ∧ j ∉ p.signers c := ⟨tg.2.2 c (mem_sdiff.1 hj).1, (mem_sdiff.1 hj).2⟩
  refine .fmap ?_
  obtain ⟨_, b₀⟩ := O.batch (χ := χ) (n := 0) parts hp J fit.room.1 (fit.salts _ _) fit.strings fit.back sk v₀
  refine (b₀ m₀ _ (g₀ ▸ waiting_first Z) (room_kits most q) (g₀ ▸ ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => rfl, fun _ => ⟨.inl rfl, nofun⟩⟩) (k₀ k₁) (fun _ _ => nofun) 0
    nofun).seq fun ⟨o₀, m₂, u₂⟩ ⟨x₁, e, s₀, c₂, k₂, _, t₂, ⟨salt₀, os₀, hp₀⟩, _, p₀⟩ => ?_
  dsimp only at e s₀ c₂ k₂ t₂ os₀ hp₀ p₀ ⊢
  subst e
  obtain ⟨_, _, res₀, ran₀, pa₀, r₀⟩ := s₀.run
  refine (O.helps (shape_prog J most) pa₀ (tg.2.2 c) (o := order c .kits g salt₀) ⟨by simp [os₀], by simp [Frame.Front.number, os₀, q.1]⟩
    (fun j hj => ⟨hp₀ j (sub hj).1 (sub hj).2, by rw [t₂, g₀]; exact id⟩) k₂).seq fun ⟨_, m₃, u₃⟩ ⟨x₁', hl₀, tk₀, e, lk₀, g₃, k₃, in₀, out₀⟩ => ?_
  dsimp only at e g₃ k₃ in₀ out₀ ⊢
  subst e
  have e₃ : (get m₃).base = (get m₂).base := by rw [g₃]
  have st₀ (j) (hj : j ∈ p.signers c) : (get m₂).base.desk.book.status j 0 = .passed := by
    simpa only [loc, Book.pass, Book.setStatus, Book.mark, update_self] using congrArg (·.status 0) (s₀.took.2.2.2 j hj)
  have bt₀ : (get m₂).base.batch (rid 0) = some 0 := by rw [s₀.kept.2.2.1, update_self]
  obtain ⟨_, b₁⟩ := O.batch (χ := χ) (n := 1) parts hp J fit.room.1 (fit.salts _ _) fit.strings fit.back sk v₁
  rw [s₀.kept.2.1]
  refine (b₁ m₃ _ (e₃ ▸ (shut_like s₀ lk₀).before) (e₃ ▸ room_nonces most q s₀) (g₃ ▸ ⟨c₂.same, c₂.signers, c₂.named⟩) k₃
    (fun _ j _ hj => e₃ ▸ ⟨0, _, bt₀, by rw [s₀.took.1, q.2.2.1]; rfl, rfl, rfl, st₀ j hj⟩) 0 nofun).seq
    fun ⟨o₁, m₄, u₄⟩ ⟨x₂, e, s₁, c₄, k₄, h₄, t₄, ⟨salt₁, os₁, hp₁⟩, f₄, _⟩ => ?_
  dsimp only at e s₁ c₄ k₄ h₄ t₄ os₁ hp₁ f₄ ⊢
  subst e
  rw [e₃] at s₁ os₁
  obtain ⟨_, _, res₁, ran₁, pa₁, r₁⟩ := s₁.run
  refine (O.helps (shape_prog J most) pa₁ (tg.2.2 c) (o := order c .nonces (rid 0) salt₁)
    ⟨by simp [os₁], by simp [Frame.Front.number, os₁, os₀, q.1, Run.Honest.order, List.idxOf_cons]⟩
    (fun j hj => ⟨hp₁ j (sub hj).1 (sub hj).2, by rw [t₄, g₃]; exact fun y => by have := (out₀ j 1 fun z => nomatch z.2).1.1 y; rw [t₂, g₀] at this; exact this⟩) k₄).seq
    fun ⟨_, m₅, u₅⟩ ⟨x₂', hl₁, tk₁, e, lk₁, g₅, k₅, in₁, out₁⟩ => ?_
  dsimp only at e g₅ k₅ in₁ out₁ ⊢
  subst e
  have e₅ : (get m₅).base = (get m₄).base := by rw [g₅]
  obtain ⟨bt₁, rm₂⟩ := room_attempts most q s₀ fit.room.2.1 s₁
  obtain ⟨bare, b₂⟩ := O.batch (χ := χ) (n := 2) parts hp J fit.room.1 (fit.salts _ _) fit.strings fit.back sk v₂
  obtain ⟨y₀, hy, fin⟩ := pt st g rid 0 _ _ _ _ _ _ _ q.2.2.1 q.2.2.2 s₀ s₁ bare
  rw [s₁.kept.2.1]
  refine .fmap ((b₂ m₅ _ (e₅ ▸ (shut_like s₁ lk₁).before) (e₅ ▸ rm₂) (g₅ ▸ ⟨c₄.same, c₄.signers, c₄.named⟩) k₅ (fun _ _ => nofun) y₀
    fun _ => by rw [e₅, bt₁]; exact hy).mono fun ⟨o₂, m₆, u₆⟩ _ ⟨x₃, e, s₂, c₆, k₆, h₆, t₆, ⟨salt₂, os₂, _⟩, f₆, _⟩ => ?_)
  dsimp only at e s₂ c₆ k₆ h₆ t₆ os₂ f₆ ⊢
  rw [e₅] at s₂ os₂
  obtain ⟨V, hd, rdy, pass, hlp⟩ := fin _ _ _ s₂
  obtain ⟨_, _, res₂, ran₂, -, r₂⟩ := s₂.run
  have hl (j) (hj : j ∈ panel c \ p.signers c) : (get m₆).helped j 0 = some (res₀ j) ∧ (get m₆).helped j 1 = some (res₁ j) := by
    rw [h₆, g₅]
    exact ⟨(out₁ j 0 fun z => nomatch z.2).2.1.trans (by rw [h₄, g₃]; exact (in₀ j hj).2.1), (in₁ j hj).2.1⟩
  have rq : (get m₆).base.desk.book.requests = [reqOf F c .kits (((get m₀).base.batch g).getD 0),
      reqOf F c .nonces (((get m₂).base.batch (rid 0)).getD 1), reqOf F c .attempts (((get m₄).base.batch (rid 1)).getD 2)] := by
    rw [s₂.took.1, s₁.took.1, s₀.took.1, q.2.2.1]; rfl
  obtain ⟨j₀, hj₀⟩ : (p.signers c).Nonempty := card_pos.1 (by have := J.profile.sizes.1; have := J.profile.sizes.2.2 c; omega)
  have l₁ := congrArg (·.status) (s₁.took.2.2.2 j₀ hj₀)
  have l₂ := congrArg (·.status) (s₂.took.2.2.2 j₀ hj₀)
  simp only [loc, Book.pass, Book.setStatus, Book.mark, update_self] at l₁ l₂
  refine ⟨_, x₃, V, hd, rfl, e, ⟨rdy, ⟨c₆.same.1, fun n hn => (c₆.named n).2 ⟨j₀, ?_⟩⟩, c₆.same.2, ?_,
    ⟨⟨_, by rw [rq]; rfl, rfl, rfl, rfl⟩, _, by rw [rq]; rfl, rfl, rfl, rfl⟩, tags_zero fit.room.1 (az _).1 roles.1 s₂, fun j hj => ⟨?_, ?_, hlp _ j (sub hj).1 ?_ ?_⟩⟩, pass, k₆,
    ⟨fun | 0 => rid 0 | 1 => rid 1 | _ => rid 2, fun j hj n hn => ?_, fun j hj n hn => ?_⟩, fun w j hj => ?_⟩
  · interval_cases n <;> simp [l₂, l₁, st₀ j₀ hj₀]
  · have : (get m₆).base.batch (rid 0) = some 0 := by
      rw [s₂.kept.2.2.1, update_of_ne (rid.injective.ne (by decide)), s₁.kept.2.2.1, update_of_ne (rid.injective.ne (by decide)), bt₀]
    simp [Run.First.desk, os₂, os₁, os₀, q.1, poolOf, Run.Honest.order, this]
  · rw [t₆, g₅]; exact (out₁ j 0 fun z => nomatch z.2).1.2 (by rw [t₄, g₃]; exact (in₀ j hj).1)
  · rw [t₆, g₅]; exact (in₁ j hj).1
  · rw [(hl j hj).1, (pa₀.2 j (sub hj).1).2.1]; rfl
  · rw [(hl j hj).2, (pa₁.2 j (sub hj).1).2.1]; rfl
  · interval_cases n
    · rw [s₂.kept.1 j 0 (by decide), s₁.kept.1 j 0 (by decide), (r₀ j hj).1]; exact congrArg some (ran₀.results j (roles.1 hj)).1
    · rw [s₂.kept.1 j 1 (by decide), (r₁ j hj).1]; exact congrArg some (ran₁.results j (roles.1 hj)).1
    · rw [(r₂ j hj).1]; exact congrArg some (ran₂.results j (roles.1 hj)).1
  · interval_cases n
    · rw [(hl j hj).1]; exact congrArg some (ran₀.results j (sub hj).1).1
    · rw [(hl j hj).2]; exact congrArg some (ran₁.results j (sub hj).1).1
  · rw [f₆ j 0 (by decide), (out₁ j 0 fun z => nomatch z.2).2.2, f₄ j 0 (by decide), ← pool_zero v₀ (az _).2]
    by_cases sg : j ∈ p.signers c
    · rw [(out₀ j 0 fun z => (mem_sdiff.1 z.1).2 sg).2.2]; exact p₀ w j sg
    · exact (in₀ j (mem_sdiff.2 ⟨hj, sg⟩)).2.2 w

end MoulinCores.Run.Signs.First
