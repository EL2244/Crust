import MoulinHelped.Proof.GateFindFirst
import MoulinHelped.Proof.GateFindTwin
import MoulinHelped.Proof.GateFindWalk
import MoulinHelped.Proof.GateLife
import MoulinHelped.Proof.LinkFindOuter
open MoulinHelped.Packed
noncomputable section
namespace MoulinHelped.ByteBlame.Road.Gate.Empty
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped.Linking MoulinHelped.Linking.Keep MoulinHelped.Linking.Mch MoulinHelped.ByteBlame.Finding MoulinHelped.ByteBlame.Road.Empty
open Moulin.Engine (nth)
open Common.Hop (noDraw_call)
variable {G : Setup} {α : Type} {k : Kit G} {g : Fix'} {N : ℕ} {m : CoordRuns G} {z : St G} {ω : Ledger G}

section
variable (F : Facts) (ok : k.Ok) (law : Lawful g)
include F ok law

theorem firm (p : HubM G α) (hz : Good k g z) (t : Tied z.2) : GivesM k g N p m z ω fun _ _ z _ => Good k g z ∧ Tied z.2 :=
  WpM.steady (I := fun z _ => Good k g z ∧ Tied z.2) (fun _ x z y z' h u => ⟨good_steady F ok law x z y z' h.1 u, (path_on u).2 h.2⟩)
    (fun _ _ _ _ h => h) ⟨hz, t⟩
theorem paid (p : HubM G α) {key} (hz : Good k g z) (h : Bad g key z ∨ Out g N z ω) :
    GivesM k g N p m z ω fun _ _ z ω => Bad g key z ∨ Out g N z ω := by
  refine (WpM.steady (I := fun z ω => Good k g z ∧ (Bad g key z ∨ Out g N z ω)) (fun _ x z y z' h u => ⟨good_steady F ok law x z y z' h.1 u,
    h.2.imp (·.grown (F.frames G k g ok law x z y z' h.1 u).1) (Or.imp (·.trans_le (path_on u).1.names.length_le)
      (Or.imp_left fun ⟨f, mf, v⟩ => ⟨f, (path_on u).1.firsts.subset mf, v⟩))⟩)
    (fun z ω x y h => ⟨h.1, h.2.imp_right (Or.imp_right (Or.imp_right fun u => ?_))⟩) ⟨hz, h⟩).mono fun _ _ _ u => u.2
  cases x <;> simp only [noted, Ledger.note, Bool.or_eq_true] <;> tauto
theorem batch_some (early : EarlyM) (a : CorruptReply G) (S : List (Party G)) (i K n) (hz : Good k g z) (t : Tied z.2)
    (sorted : S = S.toFinset.sort (· ≤ ·)) (tok : (Task.batch S.toFinset a.key K).Ok) (few : Find.Few (Task.batch S.toFinset a.key K))
    (hi : i ∈ (Task.batch S.toFinset a.key K).holders) :
    GivesM k g N (batchM a S i K n) m z ω fun y _ z' ω' => (Bad g (a.key, []) z' ∨ Out g N z' ω') ∨ ∀ x ∈ y.1, Finding.Nonempty x := by
  obtain ⟨x, one⟩ : ∃ x : ℕ × ℕ, ∀ key', Keep.Held z.1 key' a.name a.key.committee → key'.rho = a.key.rho → key'.t = a.key.t → key' = rk a.key x := by
    by_cases e : ∃ key', Keep.Held z.1 key' a.name a.key.committee ∧ key'.rho = a.key.rho ∧ key'.t = a.key.t
    · obtain ⟨key, ⟨-, x, hx, h1, rfl⟩, -⟩ := e
      refine ⟨(x.2.2.1.runNo, x.2.2.1.keyNo), ?_⟩
      rintro ⟨no, of, home, rho, T⟩ ⟨rfl, y, hy, h2, h3⟩ rfl rfl
      obtain ⟨e1, e2⟩ := (hz.1.1.recs x hx).2 y hy (h1.trans h2.symm)
      rw [rk, e1, e2, h3]
    · exact ⟨0, fun key' h1 h2 h3 => (e ⟨key', h1, h2, h3⟩).elim⟩
  have E := early G k g ok law N S (rk a.key x) K i a.committee a.name m z ω hz t sorted ⟨tok, rfl⟩
    (fun u v => Twin.roots S.toFinset K a.key (a.key.runNo, a.key.keyNo) x ▸ few u v) ((Twin.holders S.toFinset K a.key (a.key.runNo, a.key.keyNo) x).le hi) one
  unfold batchM
  refine .then ((yields_oracles F ok law hz (noDraw_call _)) _ _ (.then (((yields_hash F ok law hz _ _).bind (yields_hash F ok law hz _ _)) _ _ ?_)))
  refine GivesM.bind (GivesM.mark fun y hy => GivesM.bind ?_)
  have E' := earlyM_twin S.toFinset K a.key (a.key.runNo, a.key.keyNo) x (l := { party := i, task := .keygen 0, parts := _, runBelow := .inl 0, first := 0, keys := 0 })
    (h := []) (Q := fun e _ z' ω' => Bad g (a.key, []) z' ∨ Out g N z' ω' ∨ ∀ y ∈ e, Finding.Nonempty y) (E y hy)
  rw [← member_twin S.toFinset K a.key (a.key.runNo, a.key.keyNo) x i] at E'
  refine (GivesM.and E' (firm F ok law _ hz t)).mono fun e m₁ z₁ ω₁ ⟨u, g₁, _⟩ => ?_
  rcases or_assoc.2 u with u | u
  · exact (paid F ok law _ g₁ u).mono fun _ _ _ _ => .inl
  rcases e with y | ⟨κ, l, h, c⟩
  · exact GivesM.pure (.inr u)
  refine GivesM.up (Gives.map ((all_gives (P := fun y : Option (Finding G) × Bool => ∀ x ∈ y.1, Finding.Nonempty x)
    ((late_some _ _ _ _ _ _ _ _).bind ?_)).mono fun _ _ _ => .inr))
  rintro (y | ⟨_ | p, l, c⟩) w
  exacts [all_pure w, all_pure nofun, waves_some _ _ _ _ _]
theorem life_some (early : EarlyM) (batchRule : BatchRule) (a : CorruptReply G) {K : ℕ} (hk : 4 ≤ K ∧ K ≤ 32 ∧ 4 ∣ K) (n : ℕ) {p : Selector G}
    (hz : Good k g z) (t : Tied z.2) (hp : p.Inv a.key.committee G.corrupt) :
    GivesM k g N (lifeM a K n p) m z ω fun y _ z' ω' => (Bad g (a.key, y.2.2) z' ∨ Out g N z' ω') ∨ ∀ x ∈ y.2.1, x.2.Nonempty := by
  have hG := ok.1
  have hC : #(G.corrupt ∩ G.members a.key.committee) ≤ G.f a.key.committee := by rw [inter_comm]; exact (hG.2 _).2.1
  induction n generalizing p z m ω with
  | zero => exact GivesM.pure (.inr nofun)
  | succ n ih =>
    rw [lifeM]
    refine .then (Gives.hear fun a' z₁ hf => ?_)
    have h₁ := (good_steady F ok law).free hf hz
    have t₁ := ((steady_on z).free hf ⟨.refl _, t⟩).2
    split
    swap; · exact GivesM.pure (.inr nofun)
    rename_i p₁ i W e
    have e1 : (p.pick a.key.committee a'.search).1 = p₁ := congrArg Prod.fst e
    have e2 : (p.pick a.key.committee a'.search).2 = some (i :: W) := congrArg Prod.snd e
    obtain ⟨inv, picked, -⟩ := pickInv G a.key.committee G.corrupt p a'.search hp
    have pk := picked _ e2
    obtain ⟨hA, nd, up, hon⟩ := Bound.pick_prefix e2
    have len : G.threshold a.key.committee ≤ (i :: W).length := (G.le_least _).1.trans ((pick_size hp e2).trans (List.toFinset_card_le _))
    obtain ⟨c1, c2⟩ := Bound.chosen_fits ok.1 a'.signers (nd.sublist hA.sublist) (fun j hj => hon j (hA.subset hj)) len
    have tok : (Task.batch (i :: W).toFinset a.key ⟨if p₁.failed then 4 else K, 0, 0, chosenSigners a.key.committee (i :: W) a'.signers⟩).Ok :=
      ⟨fun j hj => (pk.2.1 j (List.mem_toFinset.1 hj)).1, ⟨i, by simp [Task.parties]⟩, ⟨pick_size hp e2, c1, c2⟩, by
        dsimp only; split_ifs
        exacts [⟨by decide, by decide, by decide, .inl ⟨rfl, rfl⟩⟩, ⟨hk.1, hk.2.1, hk.2.2, .inl ⟨rfl, rfl⟩⟩]⟩
    subst e1
    obtain ⟨okw, keep, -⟩ := Bound.widen_task ok.1 e2 tok
    obtain ⟨hWS, hSA⟩ := Bound.widen_between (ρ := a.key.committee) (p.pick a.key.committee a'.search).1 hA
    have few := widen_few (p.pick a.key.committee a'.search).1 (i :: W) a.key (if (p.pick a.key.committee a'.search).1.failed then 4 else K)
    generalize (p.pick a.key.committee a'.search).1.widen a.key.committee (i :: W) = sw at okw keep hWS hSA few ⊢
    rcases sw with ⟨S, k', w⟩
    dsimp only at okw keep hWS hSA few ⊢
    have sorted := ((List.toFinset_sort _ (nd.sublist hSA.sublist)).2 (up.sublist hSA.sublist)).symm
    have hi := keep ▸ List.mem_toFinset.2 (List.mem_cons_self (a := i) (l := W))
    have right := givesM_erase (N := N) (ω := ω) (erase_batch .. ▸ batchRule G k g ok law a S i _ n m z₁ h₁ sorted okw hi)
    refine GivesM.bind (((batch_some F ok law early a S i _ n h₁ t₁ sorted okw (few _) hi).and
      (right.and (firm F ok law _ h₁ t₁))).mono fun ⟨y, b, r₁⟩ m₂ z₂ ω₂ ⟨u, h, h₂, t₂⟩ => ?_)
    rcases u with u | u
    · exact (paid F ok law _ h₂ u).mono fun _ _ _ _ v => .inl (v.imp_left (·.more (List.nil_subset _)))
    rcases h with h | ⟨le, h⟩
    · exact GivesM.bind ((paid F ok law _ h₂ (.inl h)).mono fun _ _ _ _ v => GivesM.pure (.inl (v.imp_left (·.more (List.subset_append_left ..)))))
    have inv' : (p.after a.key.committee a'.search b).Inv a.key.committee G.corrupt := by cases b; exacts [inv, inv.failed false]
    rcases y with _ | y
    · exact GivesM.bind ((ih (p := p.after a.key.committee a'.search b) h₂ t₂ inv').mono fun r m₃ z₃ ω₃ h₃ => GivesM.pure
        (h₃.imp_left (Or.imp_left (·.more (List.subset_append_right ..)))))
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
      refine GivesM.bind ((ih (p := (p.after a.key.committee a'.search b).note a.key.committee (i :: W) y) h₂ t₂ inv'').mono fun r m₃ z₃ ω₃ h₃ => GivesM.pure
          (h₃.imp (Or.imp_left (·.more (List.subset_append_right ..))) fun h₃ x hx => ?_))
      rcases List.mem_cons.1 hx with rfl | hx
      exacts [u y rfl, h₃ x hx]
omit ok law in
theorem empty_of (early : EarlyM) (batchRule : BatchRule) : EmptyM := fun G k g ok law N n pk x => by
  refine .then (Gives.hear fun a z hf => GivesM.bind ?_)
  have hz := (good_steady F ok law).free hf ((F.goods G k g ok law).2 pk x)
  have t := ((steady_on _).free hf ⟨.refl _, tied_begun pk x⟩).2
  refine (life_some (p := {}) F ok law early batchRule a ?_ n hz t
    ⟨by simp, List.nodup_nil, by simp, List.nodup_nil, by simp, List.Pairwise.nil⟩).mono fun y m' z' ω' h => GivesM.pure h
  split_ifs with e
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at e
    omega
  · omega
end
theorem empty_holds : EmptyM :=
  empty_of facts (earlyM_of facts (startsFirst facts shutStep vaulted) (repliesFirst facts)) batch_holds
end MoulinHelped.ByteBlame.Road.Gate.Empty
