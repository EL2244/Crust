import MoulinHelped.Proof.CallLateAll
import MoulinHelped.Proof.CallWalks
import MoulinHelped.Proof.Fast.CallGateBrief
import MoulinHelped.Proof.Fast.CallGateBriefRule
import MoulinHelped.Proof.GateEarly
import MoulinHelped.Proof.GateLate
open MoulinHelped.Fast
noncomputable section
namespace MoulinHelped.ByteBlame.Road.Gate
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped.Linking MoulinHelped.Linking.Keep MoulinHelped.Linking.Mch
open Common.Hop (noDraw_call)
variable {G : Setup} {α β : Type} {k : Kit G} {g : Fix'} {K : Party G → Party G → ℕ} {key : KeyInfo × List Bytes} {l : Link G} {m : CoordRuns G} {z : St G}

section
theorem late_ending {S} {P : β → Prop} (p : PostCommit G β) : ∀ {l v x new opens c due m z}, Ending P p →
    Gives k g (coordAfterCommit S p l v x new opens c due) m z fun y _ _ => ∀ b l c, y = .inr (some b, l, c) → P b := by
  induction p with
  | done b =>
    intro l v x new opens c due m z h
    rw [late_done]
    exact Gives.anyBind fun y _ _ => Gives.pure fun b' _ _ e => by revert e; split_ifs <;> intro e <;> cases e <;> exact h
  | fail =>
    intro l v x new opens c due m z _
    rw [late_fail]
    exact Gives.anyBind fun y _ _ => Gives.pure fun b' _ _ e => by revert e; split_ifs <;> intro e <;> cases e
  | ask y f ih => intro l v x new opens c due m z h; rw [coordAfterCommit]; exact Gives.anyBind fun y _ _ => ih _ (h _)
  | send s f ih =>
    intro l v x new opens c due m z h
    rw [late_fly]
    refine Gives.anyBind fun y m z => ite_gives (fun _ => Gives.pure nofun) fun _ => ite_gives (fun _ => Gives.pure nofun) fun _ => ?_
    generalize (if s.lists ∨ s.echo = ∅ then _ else _ : Option (ℕ → MoulinMajority.Vals)) = o
    cases o
    · exact Gives.pure nofun
    · exact ite_gives (fun _ => Gives.pure nofun) fun _ => Gives.anyBind fun y _ _ => ih _ _ (h _ _)
variable (F : Facts) (ok : k.Ok) (law : Lawful g)
include F ok law
theorem waves_rule {S : Finset (Party G)} {o : Party G → OutputShares} {c : Party G → ℕ} (bt : Batch l.task) (k0 : l.task.slots = 0) (ov : Over l.task S) (hi : l.party ∈ l.task.parties) (big : 17 ≤ l.n) (tr : l.attempts = 0)
    (live : l.live = 0) (ho : Lined l.task fun j => Function.update (o j) .part 0) (n : ℕ) :
    ∀ {p signed} {m : CoordRuns G} {z}, Good k g z → Paired l.task K z → (∀ τ, p.image τ ≠ none → τ < 32) →
      (∀ j ∈ l.task.parties \ G.corrupt, c j ∈ m.1 ∧ Primed l K j (o j) (c j) p z) →
      Gives k g (signingSessions l (S.sort (· ≤ ·)) c n p signed) m z fun y m' z' => Bad g key z' ∨ Le m m' ∧ ∀ x ∈ y.1, Right l.task x m' S := by
  have free {p} {m : CoordRuns G} {z z'} (hz : Good k g z) (hf : Free k g m.1 z z') (h : ∀ j ∈ l.task.parties \ G.corrupt, c j ∈ m.1 ∧ Primed l K j (o j) (c j) p z) :
      ∀ j ∈ l.task.parties \ G.corrupt, c j ∈ m.1 ∧ Primed l K j (o j) (c j) p z' := fun j hj =>
    let u := free_frame F ok law hz hf
    ⟨(h j hj).1, primed_keeps _ _ hz u.2.1 (fun e he => u.2.2 e (List.mem_singleton.1 he ▸ (h j hj).1)) (h j hj).2⟩
  induction n with
  | zero => exact fun _ _ _ _ => Gives.pure (.inr ⟨.refl _, nofun⟩)
  | succ n ih =>
    intro p signed m z hz pair few rest
    rw [signingSessions]
    refine Gives.bind (Gives.hear fun a z₁ hf => ?_)
    obtain ⟨g₁, gr, -⟩ := free_frame F ok law hz hf
    cases hsh : a.fast
    swap
    · simp only [if_true]
      split
      swap
      · exact Gives.pure (.inr ⟨.refl _, nofun⟩)
      rename_i ts msg e
      obtain ⟨h1, h2, h3⟩ := of_decide_eq_true (Option.filter_eq_some_iff.1 e).2
      have rest₁ := free hz hf rest
      have ho {j} (hj : j ∈ l.task.signers \ G.corrupt) : j ∈ l.task.parties \ G.corrupt := mem_sdiff.2 ⟨l.task.keepers_old (mem_sdiff.1 hj).1, (mem_sdiff.1 hj).2⟩
      have lenb (j) (hj : j ∈ l.task.parties \ G.corrupt) : c j < z₁.1.links.length := by
        obtain ⟨l', u, -⟩ := (rest₁ j hj).2.link
        exact (List.getElem?_eq_some_iff.1 u).1
      have door := Help.CallGate.door_brief F ok law g₁ (l := l) (K := K) (o := o) (c := c) (pool := p) (ts := ts) (msg := msg) bt live
        (fun τ h => few τ (h3 τ h)) h2 h3 rest₁
      have rule := Help.CallGate.brief_rule F ok law (lb := l) (K := K) (K' := K) (cb := c) (o := o) (p₀ := p.left ts)
        (N := z₁.1.links.length) bt ov lenb (fastSigning l.task l.party p ts msg) (l := Help.CallWire.shortLink g l ts msg) (v := {}) (new := true)
        (c := c) (q := fun j => fastSigning l.task j p ts msg) g₁ rfl rfl (fun h => h1 (List.length_eq_zero_iff.1 h)) (by show 1 ≤ l.n; omega)
        (le_refl l.n) (by show Help.CallWire.Staged _ (l.n - l.n) _; rw [Nat.sub_self]; exact Help.CallWire.staged_short ..)
        (door.mono fun y m' z' ⟨le, g', gr, helpers, said, hd, keepers⟩ => ⟨le, g', gr, fun j hj hn => ⟨le.1 (rest₁ j hj).1, helpers j hj hn⟩,
          said, hd, fun j hj => ⟨(keepers j hj).1, (keepers j hj).2.imp
            (fun h => ⟨h, (hd j ((CallWire.keepersL_old (l := Help.CallWire.shortLink g l ts msg) bt).2 (mem_sdiff.1 hj).1)).2 rfl h, nofun⟩)
            fun h => ⟨h.1, h.2.1, le.1 (rest₁ j (ho hj)).1, h.2.2⟩⟩⟩)
        (CallFlow.shortAlong _ _ _ _ _ _ _) (.inr ⟨_, _, rfl⟩)
      refine (yields_hash F ok law g₁ _ _).then (Gives.bind (Gives.map (rule.mono fun y m₂ z₂ h => ?_)))
      obtain ⟨le, g₂, gr₂, right, hold⟩ := h
      rcases y with _ | f₀
      · refine Gives.bind (Gives.hear fun a' z₃ hf' => ?_)
        obtain ⟨g₃, gr₃, -⟩ := free_frame F ok law g₂ hf'
        refine (ih g₃ ((pair.grown gr).grown (gr₂.trans gr₃)) (fun τ u => few τ fun e => u ?_)
          (free g₂ hf' fun j hj => hold rfl j hj)).mono fun y m' z' h => h.imp_right fun h => ⟨le.trans h.1, h.2⟩
        simp only [ReadyBatch.left, e, ite_self]
      · exact Gives.pure (.inr ⟨le, fun x hx => by cases hx; exact right f₀ rfl⟩)
    simp only [Bool.false_eq_true, if_false]
    split
    swap
    · exact Gives.pure (.inr ⟨.refl _, nofun⟩)
    rename_i ts msg e
    obtain ⟨h1, h2, h3⟩ := of_decide_eq_true (Option.filter_eq_some_iff.1 e).2
    have ak := (F.akins G l.task (oras g) l.party o ok.1 bt.1 bt.old.new hi ho).2 p ts msg
    refine (yields_hash F ok law g₁ _ _).then (Gives.bind ((Gives.both (I := fun z => Good k g z ∧ Paired l.task K z) ?_ ⟨g₁, pair.grown gr⟩
      (late_rule F ok law (fr := (l.task.parties \ G.corrupt).toList.map c) bt k0 ov hi ?_ _ g₁ rfl rfl big (.inr ⟨?_, rfl, zero_add _, by omega, rfl⟩)
        (pair.grown gr) (door_wave (key := key) F ok law g₁ bt live ho (fun τ h => few τ (h3 τ h)) h2 h3 (free hz hf rest)) (akin_head ak)
        (fun _ h _ => h ▸ ak) (.inr ⟨_, _, rfl⟩) nofun ?_ ?_ (ending_signing l.task l.party p ts msg) fun _ h => by simp at h) fun y m₂ z₂ ⟨g₂, pair₂⟩ h => ?_)))
    · exact fun x z y z' u v => ⟨good_steady F ok law x z y z' u.1 v, u.2.grown (F.frames G k g ok law x z y z' u.1 v).1⟩
    · exact fun z z' a b sp h j hj => let ⟨q, hq, u⟩ := h j hj; ⟨q, hq, idle_keeps z z' a b (fun e he => sp e (List.mem_singleton.1 he ▸
        List.mem_map_of_mem (mem_toList.2 hj))) u⟩
    · exact fun h => h1 (List.length_eq_zero_iff.1 h)
    · intro x hx
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
      exact (rest j (mem_toList.1 hj)).1
    · intro z h x hx l' hl e
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
      obtain ⟨_, _, l'', _, u1, -, -, -, u2, -⟩ := h j (mem_toList.1 hj)
      cases u1.symm.trans hl
      exact h1 (List.length_eq_zero_iff.1 (e.symm.trans (u2.trans tr)))
    rcases h with bad | ⟨le, h⟩
    · exact Gives.bad F ok law g₂ bad fun _ _ _ h => .inl h
    rcases y with y | ⟨b, l', c'⟩
    · exact Gives.pure (.inr ⟨le, fun x hx => by cases hx; exact h⟩)
    obtain ⟨_, -, -, h, -⟩ := h
    refine Gives.bind (Gives.hear fun a' z₃ hf' => ?_)
    obtain ⟨g₃, gr₃, -⟩ := free_frame F ok law g₂ hf'
    refine (ih g₃ (pair₂.grown gr₃) (fun τ u => few τ fun e => u ?_) (free g₂ hf' fun j hj => ⟨le.1 (rest j hj).1, .inl (h j hj)⟩)).mono
      fun y m' z' h => h.imp_right fun h => ⟨le.trans h.1, h.2⟩
    simp only [ReadyBatch.left, e, ite_self]
omit ok law in
theorem afterLock : AfterLock := by
  intro G k g ok law S key size l M L c κ word word' given n m z t hz bt ht hi h16 tr st live fit' W few' _ at' v
  have few (τ) (h : κ.revealed τ ≠ none) : τ < 32 := (few' τ h).trans_le bt.1.2.2.2.2.1
  have e : l.task = .batch S key size := ht
  clear_value t
  subst ht
  obtain ⟨s1, s2, -, s4, s5, s6, -⟩ := turned_spec (next g l (cutOf l v) v.common)
  have door := door_load (word' := word') (given := given) F ok law hz bt e (l.task.holders_subset hi) h16 tr live fit' W at'
  have n17 := s6 (congrArg (· + 1) h16)
  have sh₁ : (turned (next g l (cutOf l v) v.common)).fast = l.fast := by unfold turned; split_ifs <;> rfl
  have hs : l.fast = false := by
    obtain ⟨j₀, hj₀⟩ := honest_nonempty ok.1 (bt.1.after ok.1)
    have hj₀' : j₀ ∈ l.task.holders \ G.corrupt := by rwa [Task.after_old] at hj₀
    obtain ⟨-, a1, -, a3⟩ := at' j₀ hj₀'
    have r := (hz.1.2 (L j₀) (List.mem_of_getElem? a1)).2
    rw [a3.1] at r
    exact (W.wrote j₀ (sdiff_subset_sdiff l.task.holders_subset (Subset.refl _) hj₀')).2.1.short.symm.trans r.2.1.1.2
  replace s1 : _ = l.task.afterCommit := s1
  replace s2 : _ = l.party := s2
  replace s4 : _ = l.attempts := s4
  replace s5 : _ = l.live := s5
  clear s6
  dsimp only at door
  generalize turned (next g l (cutOf l v) v.common) = l₁ at s1 s2 s4 s5 n17 door sh₁ ⊢
  have bt₁ : Batch l.task.afterCommit := ⟨bt.1.after ok.1, by obtain ⟨K', h, -⟩ := Task.after_batch e; rw [h]⟩
  have ov : Over l.task.afterCommit l.task.parties := ⟨Task.after_old l.task ▸ l.task.holders_subset, Task.after_home l.task ▸ bt.1.1⟩
  have hi₁ : l.party ∈ l.task.afterCommit.parties := Task.after_old l.task ▸ hi
  have sub : l.task.afterCommit.parties \ G.corrupt ⊆ l.task.parties \ G.corrupt := sdiff_subset_sdiff ov.1 (Subset.refl _)
  have pair : Paired l.task.afterCommit (fun j => (L j).keys) z := fun i a j b => W.paired (by rw [h16, lockAt]; split_ifs <;> omega) i (sub a) j (sub b)
  have head : Head g l.task.afterCommit (openMaskedKey l.task.afterCommit l.party key word κ.revealed) (fun j => some <$> openMaskedKey l.task.afterCommit j key word κ.revealed) 17 := by
    intro s f e'
    cases e'
    exact ⟨nofun, fun j _ => ⟨_, _, rfl, rfl⟩⟩
  have rule := late_rule F ok law (fr := []) (n := (2816, 0)) (φ := some) (due := none) (l := l₁) bt₁ l.task.after_k ov hi₁
    (fun _ _ _ _ _ _ => trivial) _ hz s1 s2 n17.ge (.inl ⟨s4.trans tr, sh₁.trans hs, n17.symm, le_rfl, rfl⟩) pair door head
    (fun o _ ho => (F.akins G _ (oras g) l.party o ok.1 bt₁.1 bt₁.old.new hi₁ ho).1 key word κ.revealed) (.inr (loading_flies ..)) nofun nofun
    (fun _ _ => nofun) (ending_true (fun _ => rfl) _) fun _ _ => rfl
  have back {x m} (h : Right l.task.afterCommit x m l.task.parties) : Right l.task x m := by
    unfold Right at h ⊢; rwa [Task.after_after, Task.after_home] at h
  unfold rest
  refine Gives.bind (Gives.both (I := fun z => Good k g z ∧ Paired l.task.afterCommit (fun j => (L j).keys) z) ?_ ⟨hz, pair⟩ (rule.and
    (late_ending _ (loading_ending l.task.afterCommit l.party key word κ.revealed))) fun y m₂ z₂ ⟨g₂, pair₂⟩ ⟨h, im⟩ => ?_)
  · exact fun x z y z' u v => ⟨good_steady F ok law x z y z' u.1 v, u.2.grown (F.frames G k g ok law x z y z' u.1 v).1⟩
  rcases h with bad | ⟨le, h⟩
  · exact Gives.bad F ok law g₂ bad fun _ _ _ h => .inl h
  rcases y with y | ⟨_ | p, l', c'⟩
  · exact Gives.pure (.inr ⟨le, fun x hx => by cases hx; exact back (s1 ▸ h)⟩)
  · exact Gives.pure (.inr ⟨le, nofun⟩)
  obtain ⟨o, -, ho, -, h⟩ := h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h p rfl
  replace h1 := h1.trans s1
  have ho' : Lined l'.task fun j => Function.update (PostCommit.points o ⟨l₁.task, []⟩ j (.done (some p))) .part 0 := by
    rw [h1, ← s1]; simpa [PostCommit.points] using ho
  refine (waves_rule (l := l') (o := fun j => PostCommit.points o ⟨l₁.task, []⟩ j (.done (some p))) F ok law (h1 ▸ bt₁) (h1 ▸ l.task.after_k)
    (h1 ▸ ov) (h1 ▸ (h2.trans s2) ▸ hi₁) h3 (h4.trans (s4.trans tr)) ((h5 (s4.trans tr)).trans (s5.trans live)) ho' n g₂
    (by first | exact pair₂ | (rw [h1]; exact pair₂)) (fun τ u => few τ (im p l' c' rfl τ u)) fun j hj => ?_).mono
    fun y m' z' h => h.imp_right fun h => ⟨le.trans h.1, fun x hx => back (h1 ▸ h.2 x hx)⟩
  have hj' : j ∈ l₁.task.parties \ G.corrupt := by rwa [h1, ← s1] at hj
  obtain ⟨u1, u2⟩ := h6 j hj'
  refine ⟨u1, u2.imp (fun u => ⟨p, .refl p, u⟩) fun ⟨hk, u⟩ => ⟨by rwa [h1, ← s1], o j, u⟩⟩
end
theorem batchRule (F : Facts) (early : EarlyRule) (after : AfterLock) : BatchRule := fun G k g ok law a S i K n m z hz sorted tok hi => by
  suffices h : ∀ a : CorruptReply G, (Task.batch S.toFinset a.key K).Ok → i ∈ (Task.batch S.toFinset a.key K).holders →
      (∀ key', Keep.Held z.1 key' a.name a.key.committee → key'.rho = a.key.rho → key'.t = a.key.t → key' = a.key) →
      Gives k g (batch a S i K n) m z fun y m' z' => Bad g (a.key, y.2.2) z' ∨ Le m m' ∧ ∀ x ∈ y.1, Right (.batch S.toFinset a.key K) x m' by
    by_cases e : ∃ key', Keep.Held z.1 key' a.name a.key.committee ∧ key'.rho = a.key.rho ∧ key'.t = a.key.t
    · obtain ⟨key, ⟨-, x, hx, h1, rfl⟩, -⟩ := e
      rw [F.rekeyed G a x.2.2.1.runNo x.2.2.1.keyNo]
      have kp := Twin.holders S.toFinset K a.key (a.key.runNo, a.key.keyNo) (x.2.2.1.runNo, x.2.2.1.keyNo)
      refine (h { a with key := { a.key with runNo := x.2.2.1.runNo, keyNo := x.2.2.1.keyNo } } tok (kp.le hi) ?_).mono fun y m' z' u =>
        u.imp_right fun u => ⟨u.1, fun f hf => Finding.Sound.congr (u.2 f hf) ?_⟩
      swap
      · split_ifs
        exacts [by simp only [Task.partyList, sort_toFinset, Task.after_old]; exact kp.symm, rfl]
      rintro ⟨no, of, home, rho, T⟩ ⟨rfl, y, hy, h2, h3⟩ rfl rfl
      obtain ⟨e1, e2⟩ := (hz.1.1.recs x hx).2 y hy (h1.trans h2.symm)
      rw [e1, e2, h3]
    · exact h a tok hi fun key' h1 h2 h3 => (e ⟨key', h1, h2, h3⟩).elim
  intro a tok hi one
  have b : Batch (.batch S.toFinset a.key K) := ⟨tok, rfl⟩
  unfold batch
  refine (yields_oracles F ok law hz (noDraw_call _)).then ((yields_hash F ok law hz _ _).then ((yields_hash F ok law hz _ _).then ?_))
  refine Gives.bind ((early G k g ok law S a.key K i a.committee a.name m z hz sorted b hi one).mono fun e m₁ z₁ ⟨h₁, u⟩ => ?_)
  rcases u with bad | ⟨le, u⟩
  · exact Gives.bad F ok law h₁ bad fun _ _ _ u => .inl (u.more (List.nil_subset _))
  rcases e with y | ⟨κ, l', h, c⟩
  · exact Gives.pure (.inr ⟨le, fun x hx => by cases hx; exact u⟩)
  obtain ⟨l, M, L, word, given, a1, rfl, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, rfl⟩ := u
  have := after G k g ok law _ a.key K l M L c κ _ word given n m₁ z₁ h₁ b a1 hi a3 a4 a5 a6 a7 a8 a9 a10 a11
  dsimp only at this ⊢
  rw [a12, ← a1]
  rw [← a1, ← (turned_spec _).2.2.1] at this
  exact Gives.map <| this.mono fun _ _ _ u => u.imp_right fun u => ⟨le.trans u.1, u.2⟩
variable {p : Selector G}
theorem life_rule (F : Facts) (batchRule : BatchRule) (ok : k.Ok) (law : Lawful g) (a : CorruptReply G) {K : ℕ} (hk : 4 ≤ K ∧ K ≤ 32 ∧ 4 ∣ K)
    (n : ℕ) (hz : Good k g z) (hp : p.Inv a.key.committee G.corrupt) :
    Gives k g (lifetime a K n p) m z fun y m' z' => Bad g (a.key, y.2.2) z' ∨ Le m m' ∧ Lived a.key.committee p y.2.1 y.1 ∧
      ∀ x ∈ y.2.1, (∀ i ∈ x.1, i ∈ G.members a.key.committee) ∧ x.2.Sound a.key.committee G.corrupt (G.corrupt ∪ m'.2) x.1 := by
  have hG := ok.1
  have hC : #(G.corrupt ∩ G.members a.key.committee) ≤ G.f a.key.committee := by rw [inter_comm]; exact (hG.2 _).2.1
  induction n generalizing p z m with
  | zero => exact Gives.pure (.inr ⟨.refl m, .stop p, nofun⟩)
  | succ n ih =>
    rw [lifetime]
    refine Gives.bind (Gives.hear fun a' z₁ hf => ?_)
    have h₁ := (good_steady F ok law).free hf hz
    split
    · rename_i p₁ i W e
      have e1 : (p.pick a.key.committee a'.search).1 = p₁ := congrArg Prod.fst e
      have e2 : (p.pick a.key.committee a'.search).2 = some (i :: W) := congrArg Prod.snd e
      obtain ⟨inv, picked, -⟩ := pickInv G a.key.committee G.corrupt p a'.search hp
      have pk := picked _ e2
      obtain ⟨hA, nd, up, hon⟩ := Packed.Bound.pick_prefix e2
      have len : G.threshold a.key.committee ≤ (i :: W).length := (G.le_least _).1.trans ((pick_size hp e2).trans (List.toFinset_card_le _))
      obtain ⟨c1, c2⟩ := Packed.Bound.chosen_fits hG a'.signers (nd.sublist hA.sublist) (fun j hj => hon j (hA.subset hj)) len
      have tok : (Task.batch (i :: W).toFinset a.key ⟨if p₁.failed then 4 else K, 0, 0, chosenSigners a.key.committee (i :: W) a'.signers⟩).Ok :=
        ⟨fun j hj => (pk.2.1 j (List.mem_toFinset.1 hj)).1, ⟨i, by simp [Task.parties]⟩, ⟨pick_size hp e2, c1, c2⟩, by
          dsimp only; split_ifs
          exacts [⟨by decide, by decide, by decide, .inl ⟨rfl, rfl⟩⟩, ⟨hk.1, hk.2.1, hk.2.2, .inl ⟨rfl, rfl⟩⟩]⟩
      subst e1
      obtain ⟨okw, keep, -⟩ := Packed.Bound.widen_task hG e2 tok
      obtain ⟨hWS, hSA⟩ := Packed.Bound.widen_between (ρ := a.key.committee) (p.pick a.key.committee a'.search).1 hA
      generalize hw : (p.pick a.key.committee a'.search).1.widen a.key.committee (i :: W) = sw at okw keep hWS hSA ⊢
      rcases sw with ⟨S, k', w⟩
      dsimp only at okw keep hWS hSA ⊢
      refine Gives.bind ((batchRule G k g ok law a S i _ n m z₁ h₁
        ((List.toFinset_sort _ (nd.sublist hSA.sublist)).2 (up.sublist hSA.sublist)).symm okw
        (keep ▸ List.mem_toFinset.2 List.mem_cons_self)).both (good_steady F ok law) h₁ fun ⟨y, b, r₁⟩ m₂ z₂ h₂ h => ?_)
      rcases h with h | ⟨le, h⟩
      · exact Gives.bind (Gives.bad F ok law h₂ h fun _ _ _ u => Gives.pure (.inl (u.more (List.subset_append_left ..))))
      have inv' : (p.after a.key.committee a'.search b).Inv a.key.committee G.corrupt := by cases b; exacts [inv, inv.failed false]
      rcases y with _ | y
      · refine Gives.bind ((ih (p := p.after a.key.committee a'.search b) h₂ inv').mono fun r m₃ z₃ h₃ => Gives.pure ?_)
        exact h₃.imp (·.more (List.subset_append_right ..)) fun h₃ => ⟨le.trans h₃.1, .well _ b h₃.2.1, h₃.2.2⟩
      · have hy : y.Sound a.key.committee G.corrupt (G.corrupt ∪ m₂.2) (if y.misfit.isSome then i :: W else S) := by
          refine Finding.Sound.congr (h y rfl) ?_
          by_cases u : y.misfit.isSome
          · rw [if_pos u, if_pos u, Task.partyList, sort_toFinset, Task.after_old, keep]
          · rw [if_neg u, if_neg u]; exact sort_toFinset ..
        have fs : FailSeats a.key.committee a'.search p (if y.misfit.isSome then i :: W else S) y :=
          ⟨⟨_, e2, by split_ifs; exacts [List.prefix_rfl, hWS]⟩, by split_ifs; exacts [hA, hSA], fun u => by rw [if_pos u]; exact e2⟩
        have pk' : Picked a.key.committee (p.after a.key.committee a'.search b) (if y.misfit.isSome then i :: W else S) := by
          cases b <;> exact fs.picked hp
        have inv'' := noteInv G _ _ _ _ _ _ hG hC inv' pk' hy
        rw [← note_set _ _ (W := i :: W) y fun u => if_pos u] at inv''
        refine Gives.bind ((ih (p := (p.after a.key.committee a'.search b).note a.key.committee (i :: W) y) h₂ inv'').mono
          fun r m₃ z₃ h₃ => Gives.pure ?_)
        refine h₃.imp (·.more (List.subset_append_right ..)) fun h₃ => ⟨le.trans h₃.1, ?_, fun x hx => ?_⟩
        · have lv := Lived.fails (ρ := a.key.committee) a'.search b e2 h₃.2.1
          rwa [hw] at lv
        rcases List.mem_cons.1 hx with rfl | hx
        · exact ⟨fun j hj => (pk'.2.1 j hj).1, hy.grow (union_subset_union_right h₃.1.2)⟩
        · exact h₃.2.2 x hx
    · exact Gives.pure (.inr ⟨.refl m, .stop p, nofun⟩)
theorem paths (F : Facts) (batchRule : BatchRule) : Paths := fun G k g ok law n pk x => by
  refine Gives.bind (Gives.hear fun a z hf => Gives.bind ?_)
  have hz := (good_steady F ok law).free hf ((F.goods G k g ok law).2 pk x)
  refine (life_rule (p := {}) F batchRule ok law a ?_ n hz
    ⟨by simp, List.nodup_nil, by simp, List.nodup_nil, by simp, List.Pairwise.nil⟩).mono fun y m' z' h => Gives.pure (h.imp_right (·.2))
  split_ifs with e
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at e
    omega
  · omega
theorem batch_holds : BatchRule := batchRule facts (earlyRule facts) (afterLock facts)
theorem paths_hold : Paths := paths facts batch_holds
end MoulinHelped.ByteBlame.Road.Gate
