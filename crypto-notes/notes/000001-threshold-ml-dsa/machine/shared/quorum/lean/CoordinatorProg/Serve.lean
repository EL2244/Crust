import CoordinatorProg.RTake
import CoordinatorProg.RNext
import CoordinatorProg.RCall
import CoordinatorProg.RClaim
import CoordinatorProg.ROpen
import CoordinatorProg.Cost
/-! The program of the coordinator follows PhaseCoord. -/
namespace Threshold.RPf
open E2E hiding Vec Head PartySlot
open MM hiding upd
open E2E.RO Fields Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Out Threshold.JPf Threshold.JCode Threshold.Code Classical
open Threshold.Pf (Coefs IsA IsC Tern)
variable (O : Oracle) {o : Ops} {s : Sheet} {D : PhaseCoord} {pub sec hd st cb pc ks sig a b m x out : Vec} {i u j k l : Nat}

theorem did_of {z : Store} {r : Bytes} {Q : Vec → Vec → Prop} {R : Store → Prop} {t : Events} (g : Ran r Q t)
    (e : ∀ a b, Q a b → R (a.toList, b.toList)) : Did z t r R := by
  obtain ⟨a, b, rfl, q⟩ := g
  exact ⟨by simp, List.mem_cons_of_mem _ List.mem_cons_self, rfl, e a b q⟩
theorem sv_ext {α : Type} (d : α) {x y : List α} (e : x.length = y.length) (c : ∀ t, t < x.length → x.getD t d = y.getD t d) : x = y :=
  List.ext_getElem e fun t a b => by
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem a, List.getElem?_eq_getElem b, Option.getD_some] using c t a
theorem opt_eq {α : Type} {n : Nat} {d : α} {x y : Option (List α)} (e : x.isSome.toNat = y.isSome.toNat) (a : ∀ v, x = some v → v.length = n)
    (b : ∀ v, y = some v → v.length = n) (c : ∀ t, t < n → (x.getD []).getD t d = (y.getD []).getD t d) : x = y := by
  cases x <;> cases y <;> first | rfl | cases e | skip
  exact congrArg some (sv_ext d ((a _ rfl).trans (b _ rfl).symm) fun t ht => c t (a _ rfl ▸ ht))
theorem wd_eq {y n : Nat} {f g : Nat → FP} (u : Wd 8 a y n f) (v : Wd 8 a y n g) (t : Nat) (ht : t < n) : f t = g t :=
  val_inj ((u.2 t ht).symm.trans (v.2 t ht))
theorem one_of {o' s' D'} (W : Whole o s D pub sec) (V : Whole o' s' D' pub sec) : s.S = s'.S ∧ D.chalIx = D'.chalIx ∧ ∀ i ∈ s.S,
    (D.partySlot i).sum = (D'.partySlot i).sum ∧ (D.partySlot i).keys = (D'.partySlot i).keys ∧ (D.partySlot i).keys.length ≤ 3 ∧
      ∀ j, j < 3 → (D.partySlot i).ent (2 + j) = (D'.partySlot i).ent (2 + j) ∧ val D (2 + j) (ptP i) = val D' (2 + j) (ptP i) := by
  have H := W.fix.hd
  have G := V.fix.hd
  have w : s.S.length = s'.S.length := H.nums.2.2.2.2.1.symm.trans G.nums.2.2.2.2.1
  have f : s.f = s'.f := H.nums.2.2.1.symm.trans G.nums.2.2.1
  have e : ∀ u, u < s.S.length → s'.at u = s.at u := fun u hu => Fin.ext ((G.place u (w ▸ hu)).symm.trans (H.place u hu))
  refine ⟨List.ext_getElem w fun u a b => by rw [← (H.mem a).2.2, ← (G.mem b).2.2, e u a], W.st.nums.1.symm.trans V.st.nums.1, fun i hi => ?_⟩
  obtain ⟨u, hu, rfl⟩ := H.pos hi
  have x := W.partySlots.2.2 u hu
  have y := V.partySlots.2.2 u (w ▸ hu)
  rw [e u hu] at y
  have n := x.flags.nums.2.2.2.2.2.symm.trans y.flags.nums.2.2.2.2.2
  refine ⟨opt_eq (x.flags.have'.2.1.symm.trans y.flags.have'.2.1) x.ok.sum y.ok.sum fun t ht => (x.data.sum t ht).symm.trans (y.data.sum t ht),
    List.ext_getElem n fun c a b => sv_ext 0 ((x.ok.keys.2 _ (List.getElem_mem a)).trans (y.ok.keys.2 _ (List.getElem_mem b)).symm) fun t ht => ?_,
    x.ok.keys.1, fun j hj => ⟨?_, ?_⟩⟩
  · have := wd_eq (x.data.keys (c + 1) a) (y.data.keys (c + 1) b) t (x.ok.keys.2 _ (List.getElem_mem a) ▸ ht)
    simpa only [List.getD_cons_succ, List.getD_eq_getElem?_getD (l := PartySlot.keys _), List.getElem?_eq_getElem a, List.getElem?_eq_getElem b,
      Option.getD_some] using this
  · have c : cap s' (2 + j) = cap s (2 + j) := by rw [cap, cap, if_neg (by omega), if_neg (by omega), Sheet.part, Sheet.part, w, f]
    exact opt_eq ((x.flags.ents _ (by omega)).symm.trans (y.flags.ents _ (by omega))) (fun _ g => (x.ok.ent _ _ g).2) (fun _ g => c ▸ (y.ok.ent _ _ g).2)
      (wd_eq (x.data.ent _ (by omega)) (c ▸ y.data.ent _ (by omega)))
  · have l : ∀ s : Sheet, s.len (2 + j) = 1 := fun s => by rw [Sheet.len, if_neg (by omega), if_neg (by omega)]
    have a := W.cb.2.2 (2 + j) (by omega)
    have b := V.cb.2.2 (2 + j) (by omega)
    have a2 := a.2 (u + 1) hu
    have b2 := b.2 (u + 1) (w ▸ hu)
    rw [l, ptAt, if_neg (by omega), Nat.add_sub_cancel] at a2 b2
    rw [e u hu] at b2
    refine congrArg (·.getD []) (opt_eq (n := 1) ?_ (fun v g => ?_) (fun v g => ?_) (wd_eq a2 b2))
    · rw [Option.isSome_map, Option.isSome_map]; exact (W.st.known.1 _ (by omega)).symm.trans (V.st.known.1 _ (by omega))
    · obtain ⟨c, c1, rfl⟩ := Option.map_eq_some_iff.1 g; exact (a.1 c c1 _).trans (l _)
    · obtain ⟨c, c1, rfl⟩ := Option.map_eq_some_iff.1 g; exact (b.1 c c1 _).trans (l _)
theorem rd_rep (n t : Nat) : (List.replicate n 0).toArray.size = n ∧ rd (List.replicate n 0).toArray t = 0 :=
  ⟨by simp, by rw [rd_toArray, List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl⟩
theorem serves_keep : Serves coordinator claims fun o x z => Keep o x z.1.toArray z.2.toArray := by
  have bd : ∀ {l : Bytes}, IsBytes l → Bnd l.toArray 256 := Bnd.toArray (by decide)
  have mk : ∀ {O} e {a b c d f g : Bytes} {Q}, (phaseEntry e).Gives O [a.toArray, b.toArray, c.toArray, d.toArray, f.toArray, g.toArray] Q →
      Q (marks O (phaseEntry e) [a, b, c, d, f, g]) := fun e _ _ _ _ _ _ _ x => Proc.Gives.marks (ins := [_, _, _, _, _, _]) (CoordinatorProg.phaseEntry_fits e ..) x
  refine ⟨fun O o T req M pub yp b1 b2 b3 b4 => ?_, fun O o T x z a k K ba hk => ?_,
    fun O o T x z b K hb => ?_, fun O o T x z k lk K h1 h2 h3 => ?_, fun O o T x z i u k K h1 h2 h3 => ?_, fun o x z K i hi lk => dial_bytes K hi lk,
    fun o o' s D s' D' z => one_of, CoordinatorProg.coordinator_cost⟩
  · have g := fun y R => mk .r_open (open_gives O T (bd b1) (bd b2) (bd b3) (bd b4) ⟨(rd_rep (2 ^ 20) 0).1, fun t => (rd_rep _ t).2⟩
      ⟨(rd_rep (2 ^ 25) 0).1, fun t => (rd_rep _ t).2⟩ (y := y) R)
    exact ⟨fun s R => did_of (g (some s) R) fun _ _ q => q, fun R => did_of (g none R) fun _ _ q => q⟩
  · exact did_of (mk .r_take (take_gives O T K (bd ba) rfl hk _ _)) fun _ _ q => q
  · exact did_of (mk .r_next (next_gives O T K rfl hb _ _ _)) fun _ _ q => q
  · exact did_of (mk .r_call (call_gives O K rfl ⟨h1, h2⟩ h3 _ _ _)) fun _ _ q => q
  · exact did_of (mk .r_claim (claim_gives O T K rfl ⟨h1, h2, h3⟩ _ _ _)) fun _ _ q => by rw [q.1, q.2]
/-- **The coordinator follows PhaseCoord.** -/
theorem serves : ∃ Rep, Serves coordinator claims Rep := ⟨_, serves_keep⟩
end Threshold.RPf
