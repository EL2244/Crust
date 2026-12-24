import Refine.GlazeDealer.Proof.Keys.Ready
/-! # Entries load -/
noncomputable section
namespace Refine.Glaze.Dealer
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze Classical
open Common (Bytes Fq q)
open Fips204 (R Rq real)
open Refine.Mldsa (par Gives read)
open List (range Forall₂)


theorem ip_inj {a b : Ints} (h : ip a = ip b) : a = b := Std.Array.ext _ _ (List.ext_getElem (by simp) fun i h1 _ => by
  have hi : i < 256 := by simpa using h1
  have := congrArg (·[i]!) h
  simp only [ip_get! _ _ hi] at this
  rw [← getElem!_pos, ← getElem!_pos]
  exact IScalar.eq_of_val_eq this)
theorem entries_load [Ext] {l r d p A u M E κ} (hw : Words64)
    (hr : IsListed r) (ed : params.derive r = ok d) (e : entries l r d p A u M = .ok κ) (h : AreEntries r p M E κ) :
    Loading l r p A u E.val (Fitted r) := by
  intro x ex
  unfold entries at e
  split_ifs at e with c
  obtain ⟨⟨s1, n, s2⟩, -, W⟩ := c
  have D : Derives r d := (of_ok (P := fun d => Derives r d ∧ Sized r d) (Wide.rowsHold.1 r hr) ed).1
  have f : d.format = r.format := D.format.1
  refine (between (P := fun e k => list.load x l e = .ok (.Ok k)) (Q := fun k m => (Takes k m ∧ k.tested.rest.x = m.rest) ∧ nats k.set.val = ids M ∧
    Small 31 (ip k.tested.kappa) ∧ Nonce.KeyIn (par (setOf r.format)).l (par (setOf r.format)).k (Nonce.restOf k.tested) ∧
    ∀ (G : session.Group) O, G.row = r → G.derived = d → bytes x.val = digest O.H "glaze/pool-group" [(setting G).pk] →
      (setting G).tag.isSome = (setting G).centred → (keyOf k).Fits O (setting G)) ((within (unzip (checked_ok e) h)).imp ?_)).elim
    fun K ⟨h1, h2⟩ => ?_
  swap
  · refine ⟨K, h1, fitted_of W (h2.imp fun _ _ z => z.1), fun g A' L file made gr gp gu hA hf => ?_⟩
    subst gr gp gu
    cases hA
    obtain rfl : d = g.derived := by have := made.derived; rw [ed] at this; simpa using this
    refine ready_of W n (h2.imp fun k m ⟨z1, z2, z3, z4, z5⟩ => ⟨z1.1, z2, z3, z4, fun O hO => z5 g O rfl rfl (by rw [hO]; exact ex) ?_⟩)
    have t := made.steering
    cases file with
    | none => simp [setting, t.2, hf.1 rfl]
    | some y =>
      obtain ⟨-, _, _, _, -, -, t⟩ := t
      have : g.row.dev0.val ≠ 0 := fun z => nomatch hf.2 z
      simp [setting, t, this]
  rintro y m ⟨hm, k, ⟨γ, v⟩, z, z1, z2, z3, z4, z5⟩
  simp only [Prod.mk.injEq] at z
  obtain ⟨y1, y2, y3, y4, y5⟩ := z
  obtain ⟨m1, m2, m3⟩ := W.sized m hm
  have names : Listed.Names l r y := by
    refine ⟨⟨s1, ?_, z2 ▸ s2⟩, Start.mem_nats.1 ?_, y5 ▸ m3, y2 ▸ m1, y3 ▸ m2, y4 ▸ (W.apart m hm).1, fun j hj => W.placed.2 _ ?_,
      z2 ▸ W.placed.1, z5⟩
    · rw [← n, ← List.length_map (fun m : dealer.Member => m.id.val), ← ids, ← z2, nats_length]
    · rw [z2, y1]; exact List.mem_map_of_mem hm
    · rw [← z2]; exact Start.mem_nats.2 hj
  have er : restOf m = ⟨y.rest, y.scale⟩ := by rw [restOf, y3, y4]
  have ek : k = KeyCheck.selfAdjoint (ints y.kappa.val) := by
    have v := v
    simp only [Listed.verdict, Listed.check] at v
    split_ifs at v
    obtain rfl := (Prod.mk.inj (Except.ok.inj v)).1
    dsimp only at z3
    rw [Listed.kappa, Play.half_back _ (by simp)] at z3
    rw [z3, Listed.kappa]
  have short : Listed.ShareFits r y := ⟨y2 ▸ W.short m hm, fun z => by rw [y2, y3]; exact W.rests z m hm⟩
  rw [er, ek] at v
  have stamp : Listed.stamp (bytes x.val) y = bytes y.digest.val := by rw [ex, z4]
  obtain ⟨K, k1, -, k0, -, k2, k3, ⟨P, -⟩, k4⟩ := shaped.2.2.1 x l y r d γ hw hr z1.symm names ed stamp short v
  have ld := (Listed.claim.2.2.2.2.2 x l y hw).2 r d hr z1.symm names ed
  rw [if_pos ⟨stamp, short, _, v, Play.half_back _ (by simp [ints])⟩, k1] at ld
  obtain ⟨κ', eκ, ld⟩ := ld
  obtain rfl : κ' = K.tested.kappa := ip_inj (eκ.trans k0.symm)
  obtain ⟨T, eT, keeps, -⟩ := spec_imp_exists (shaped.1 r d _ _ _ hw P)
  have fields : K.id = y.id ∧ K.share = y.share ∧ K.scale = y.scale ∧ K.pairs = y.pairs ∧ K.set = y.set ∧ K.tested = T := by
    rw [eT, bind_tc_ok] at ld
    have := core.result.Result.Ok.inj (by simpa only [pure, ok.injEq] using ld)
    rw [this]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := fields
  exact ⟨K, k1, ⟨⟨f1.trans y1, f2.trans y2, f3.trans y4, f4.trans y5⟩, by rw [f6, keeps.copied.1]; exact y3⟩, f5 ▸ z2, k2,
    by simpa only [Listed.rowOf, KeyCheck.rowOf, f] using k3, k4⟩
theorem told_ok {α β : Type} {S : α → β → Prop} {a x} (h : Told S (.Ok a) x) : ∃ b, x = .ok b ∧ S a b := by
  cases x with
  | ok b => exact ⟨b, rfl, h⟩
  | error _ => exact h.elim
theorem entriesLoad_of (hE : Entries) : EntriesLoad := by
  intro _ l r p A u M E hw hr G e
  obtain ⟨d, ed, -⟩ := spec_imp_exists (Wide.rowsHold.1 r hr)
  have := (hE l _ p u M hw).2 r d A hr rfl ed G
  rw [e, spec_ok] at this
  obtain ⟨κ, e', h⟩ := told_ok this
  exact entries_load hw hr ed e' h
theorem assembledKeys_of (hA : Assembles) : AssembledKeys := by
  intro _ r π p u M A g K hw hr G e
  obtain ⟨d, ed, -⟩ := spec_imp_exists (rowsHold.1 r hr)
  have := (hA r π p u M).2 d A hw hr ed G
  rw [e, spec_ok] at this
  obtain ⟨κ, e', h⟩ := told_ok this
  obtain ⟨-, t, s, L, e1, made, ready⟩ := assembled_ready hw hr ed e' h
  have fit := assembled_fitted e' h
  cases e1
  exact ⟨A, L, .rfl, made, ready, fit, rfl⟩
theorem feeds : Feeds := by
  intro _ g A K hw R
  refine ⟨fun L Z m z k hk => joined g A L k Z hw m (R.keys k hk).1 (R.keys k hk).2.1 z,
    fun L Z file m z k hk => (joinedListed g A L file k Z hw m).2 (R.keys k hk).1 (R.keys k hk).2.1 z, fun S O P hO es ek n => ?_⟩
  obtain ⟨s1, s2, s3, s4⟩ := R.set
  have mem {i} (h : i ∈ S.set) : ∃ k ∈ K, k.id.val = i := by simpa [es] using h
  rw [← es] at s1 s2 s3 s4
  refine ⟨⟨s1, ?_, s2, fun j hj => ⟨s3 j hj, (s3 j hj).trans n⟩⟩, fun i hi => ?_, fun i hi j hj => ?_⟩
  · have := List.Nodup.length_le_of_subset (s2.imp Nat.ne_of_lt) (l₂ := range (setting g).n) fun x hx => List.mem_range.2 (s3 x hx)
    rw [List.length_range] at this
    omega
  · obtain ⟨k, hk, rfl⟩ := mem hi
    rw [ek k hk]
    exact ⟨rfl, s4 k hk, (R.keys k hk).2.2.1 O hO, (R.keys k hk).2.2.2⟩
  · obtain ⟨k, hk, rfl⟩ := mem (List.mem_toFinset.1 hi)
    obtain ⟨k', hk', rfl⟩ := mem (List.mem_toFinset.1 hj)
    simp only [ek k hk, ek k' hk']
    exact P k hk k' hk'

end Refine.Glaze.Dealer
