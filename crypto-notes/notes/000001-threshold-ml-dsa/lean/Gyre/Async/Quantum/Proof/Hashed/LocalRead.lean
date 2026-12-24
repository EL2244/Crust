import Gyre.Async.Quantum.Proof.Hashed.LocalCtx
import Gyre.Async.Quantum.Proof.Hashed.LocalKeep
open Gyre.Async.Coupling Gyre.Async.Game Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Hashed.Loc
open Gyre.Async.Arith Gyre.Async Gyre.Async.Ctx Gyre.Async.Base Gyre.Async.Game Classical
variable {L : Type} [Field L] [Algebra Fq L] {p : Game.Setup L} {u : Public} {H : Bytes → Common.Out}
  {τ : Place (V L) → V L} {π : PadName L → V L} {h h' : In (V L) → Ans L} {U : In (V L) → Prop} {x : Proc ℕ (V L)}
  {way : Way (V L)} {b : Async.Local ℕ (V L)} {c c' : Ctx Fq (V L) ℕ}
theorem lg_seven {s : Sd L} (hR : Coupling.Luck.Ranges p s) : Plan.lg s.m ≤ 7 := lg_le (hR.m.trans (by norm_num))
theorem leads_on {s i Hd l z} (hR : Coupling.Luck.Ranges p s) (o : z.sid = s ∧ z.b.unpair.1 = Hd.b ∧ z.i = i ∧ z.l = l →
    On h (stubIn z :: pathPts h (h (stubIn z)).1 (s.members.idxOf z.h) ((way.leaf l z.h).take 8)) h') :
    leads (digs p h' h') way s i Hd l z = leads (digs p h h) way s i Hd l z := by
  simp only [leads]
  by_cases n : z.sid = s ∧ z.b.unpair.1 = Hd.b ∧ z.i = i ∧ z.l = l
  swap
  · rw [decide_eq_false (p := _ ∧ _ ∧ _ ∧ _ ∧ z.frag = []) fun w => n ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1⟩]; simp
  by_cases m : (way.leaf l z.h).length = Plan.lg s.m + 1
  swap
  · simp [m]
  have o' := o n
  rw [List.take_of_length_le (by have := lg_seven hR; omega)] at o'
  rw [stubDig_on (o' _ List.mem_cons_self), stubDig_eq, climb_on _ _ _ fun y hy => o' y (List.mem_cons_of_mem _ hy)]
theorem names_of_leads {D : Digs ℕ (V L)} {s i Hd l lf} (e : leads D way s i Hd l (stub D lf) = true) :
    lf.sid = s ∧ lf.b = Hd.b ∧ lf.i = i ∧ lf.l = l := by
  simp only [leads, stub, Nat.unpair_pair, Bool.and_eq_true, decide_eq_true_eq] at e
  exact ⟨e.1.2.1, e.1.2.2.1, e.1.2.2.2.1, e.1.2.2.2.2.1⟩
section
variable (k : Inv p c h U x) (o : On h (wayPts p h c x way b) h')
include k o
theorem path_on : ∀ z ∈ tested c x b, leads (digs p h' h') way z.1 z.2.1 z.2.2.1 z.2.2.2.1 (stub (digs p h' h') z.2.2.2.2) =
    leads (digs p h h) way z.1 z.2.1 z.2.2.1 z.2.2.2.1 (stub (digs p h h) z.2.2.2.2) ∧
      (leads (digs p h h) way z.1 z.2.1 z.2.2.1 z.2.2.2.1 (stub (digs p h h) z.2.2.2.2) →
        stub (digs p h' h') z.2.2.2.2 = stub (digs p h h) z.2.2.2.2) := fun ⟨s, i, Hd, l, lf⟩ hz => by
  by_cases n : lf.sid = s ∧ lf.b = Hd.b ∧ lf.i = i ∧ lf.l = l
  swap
  · exact ⟨(Bool.eq_false_iff.2 fun w => n (names_of_leads w)).trans (Bool.eq_false_iff.2 fun w => n (names_of_leads w)).symm,
      fun w => (n (names_of_leads w)).elim⟩
  have o' : On h (leafPts p h lf ++ pathPts h (h (stubIn (stub (digs p h h) lf))).1 (s.members.idxOf lf.h)
      ((way.leaf l lf.h).take 8)) h' := fun y hy => o y (List.mem_append_left _ (List.mem_append_left _
    (List.mem_flatMap.2 ⟨_, hz, by dsimp only; rwa [if_pos n]⟩)))
  have e := stub_on (p := p) (o' _ List.mem_cons_self)
  exact ⟨by rw [e]; exact leads_on (k.ranges (k.tested _ hz)).1 fun _ y hy => o' y (List.mem_cons_of_mem _ hy), fun _ => e⟩
theorem stubs_on : ∀ z ∈ stubs x b, leads (digs p h' h') way z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 =
    leads (digs p h h) way z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 := fun ⟨_, _, _, _, _⟩ hz =>
  leads_on (k.ranges (k.stubs _ hz)).1 fun n y hy => o y (List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.2 ⟨_, hz, by dsimp only; rwa [if_pos n]⟩)))
theorem summed_on (e : Alike c c') : ∀ z ∈ summed c x b, rooted (digs p h' h') c' way z.1 z.2.1 z.2.2.1 z.2.2.2 =
    rooted (digs p h h) c way z.1 z.2.1 z.2.2.1 z.2.2.2 := fun ⟨s, i, Hd, l⟩ hz => by
  simp only [rooted, e.itemVals, e.sumName]
  refine if_ctx_congr Iff.rfl (fun _ => rfl) fun _ => ?_
  by_cases m : (way.path l).length = Plan.lg s.m
  swap
  · simp [m]
  have o' : On h (.list (totLeaf s Hd.b i l (way.total l)) :: pathPts h (h (.list (totLeaf s Hd.b i l (way.total l)))).1
      (s.members.idxOf l) ((way.path l).take 7)) h' := fun y hy => o y (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hz, hy⟩))
  rw [List.take_of_length_le (m ▸ lg_seven (k.ranges (k.summed _ hz)).1)] at o'
  rw [list_on (o' _ List.mem_cons_self)]
  exact congrArg (fun d => decide (_ ∧ _ ∧ _ = root _ _ _ _ d)) (climb_on _ _ _ fun y hy => o' y (List.mem_cons_of_mem _ hy))
theorem guard_on (e : Alike c c') (hd : ∀ z ∈ summed c x b,
    Luck.HdAgree c c' z.1 z.2.1 z.2.2.1.prev z.2.2.1.N z.2.2.1.roots z.2.2.1.masked) :
    guard c' x way (digs p h' h') b ↔ guard c x way (digs p h h) b := by
  simp only [guard, e.tested, e.live, e.summed, e.total, e.itemAt]
  refine and_congr (forall₂_congr fun z hz => ?_) (and_congr (forall₂_congr fun z hz => by rw [stubs_on k o z hz])
    (and_congr (forall₂_congr fun z hz => by rw [summed_on k o e z hz]) (and_congr_right' ?_)))
  · rw [e.valid (hd _ (mem_summed (.inl hz))) (path_on k o z hz).1 (summed_on k o e _ (mem_summed (.inl hz)))]
  · refine forall_congr' fun s => forall_congr' fun i => forall_congr' fun Hd => forall_congr' fun y => forall₃_congr fun _ _ _ =>
      forall_congr' fun hb => forall_congr' fun hy => ?_
    rw [Alike.weighs (hd (s, i, Hd, y.1) (by simp [hb, summed, hy]))]
end
theorem summed_chain : ∀ z ∈ summed c x b, Early b = true ∧ chainPts p h c x b = ptsD h z.1 z.2.1 z.2.2.1 := fun z hz => by
  rcases b with a | _ | _ | _ | _ | _ | _ | _ <;> try cases hz
  cases a <;> try cases hz
  case good s i Hd =>
    obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 hz)
    exact ⟨rfl, rfl⟩
  all_goals simp only [summed, tested, stubs, List.append_nil, List.nil_append, List.mem_map] at hz
  all_goals obtain ⟨w, hw, rfl⟩ := hz
  case forward s n i l =>
    obtain ⟨Hd, e, hw⟩ := Option.bind_eq_some_iff.1 (Option.mem_toList.1 hw)
    obtain ⟨y, -, hw⟩ := Option.bind_eq_some_iff.1 hw
    split at hw
    · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hw
      exact ⟨rfl, by simp only [chainPts, e, Option.map_some, Option.getD_some]⟩
    · cases hw
  case rebuild s n i hs =>
    rcases e : c.live x s with _ | y <;> rcases e' : countedHere .none x s n i with _ | Hd <;> simp [e, e'] at hw
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 (List.mem_of_mem_take hw)
    exact ⟨rfl, by simp only [chainPts, e', Option.map_some, Option.getD_some]⟩
  case confirm s n i l =>
    rcases e' : countedHere .none x s n i with _ | Hd
    · simp [e'] at hw
    rcases e : complaintOf .none x s n i Hd l with _ | zs
    · simp [e, e'] at hw
    simp only [e, e', Option.bind_some, Option.map_some, Option.getD_some] at hw
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 hw
    exact ⟨rfl, by simp only [chainPts, e', Option.map_some, Option.getD_some]⟩
  case relay s n i l hs =>
    rcases e' : countedHere .none x s n i with _ | Hd
    · simp [e'] at hw
    simp only [e', Option.map_some, Option.getD_some] at hw
    obtain ⟨_, -, hw⟩ := List.mem_filterMap.1 hw
    obtain ⟨y, -, hw⟩ := Option.bind_eq_some_iff.1 hw
    split at hw <;> cases hw
    exact ⟨rfl, by simp only [chainPts, e', Option.map_some, Option.getD_some]⟩
def Front (p : Game.Setup L) (h : In (V L) → Ans L) (c : Ctx Fq (V L) ℕ) (x : Proc ℕ (V L)) (way : Way (V L))
    (b : Async.Local ℕ (V L)) (h' : In (V L) → Ans L) : Prop := On h (woodPts p h c x way b) h' ∧ On h (vecPts c x b) h'
theorem trees_ne : ∀ z ∈ trees c x b, z.2.2.2.2 ≠ [] := fun z hz => by
  unfold trees at hz
  split at hz
  · next s n keys N =>
    generalize (c.live x s).filter _ = o at hz
    rcases o with _ | y
    · cases hz
    generalize c.prevFor .none x s n = o at hz
    rcases o with _ | prev
    · cases hz
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 hz
    exact mkRoot_ne
  · obtain ⟨y, -, hz⟩ := Option.bind_eq_some_iff.1 (Option.mem_toList.1 hz)
    obtain ⟨pay, -, hz⟩ := Option.bind_eq_some_iff.1 hz
    split at hz <;> cases hz
    exact mkRoot_ne
  · cases hz
theorem Front.tree (o : Front p h c x way b h') (g : guard c x way (digs p h h) b) : ∀ z ∈ trees c x b,
    rootOn (digs p h' h') z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 = rootOn (digs p h h) z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 :=
  fun z hz => root_on (trees_ne z hz) fun y hy => o.1 y (by
    rw [woodPts, if_pos g]; exact List.mem_append_right _ (List.mem_flatMap.2 ⟨z, hz, hy⟩))
theorem Front.key (o : Front p h c x way b h') (g : guard c x way (digs p h h) b) : ∀ z ∈ keyed c x b,
    (digs p h' h').leaf (keyLeaf z.1 z.2.2.1.b z.2.1 z.2.2.2.1 z.2.2.2.2.2) 0 =
      (digs p h h).leaf (keyLeaf z.1 z.2.2.1.b z.2.1 z.2.2.2.1 z.2.2.2.2.2) 0 := fun z hz => leaf_on (o.1 _ (by
    rw [woodPts, if_pos g]; exact List.mem_append_left _ (List.mem_map.2 ⟨z, hz, rfl⟩)))
theorem Front.positions {s n keys N y prev} (o : Front p h c x way (.deal (.deal s n keys N)) h') (e : Alike c c')
    (hy : c.live x s = some y) (hp : c.prevFor .none x s n = some prev) (hs : (c.actDeal .none x s n keys N).isSome) :
    (header (digs p h' h') c' s y.1 prev N keys y.2).roots.take s.n = (header (digs p h h) c s y.1 prev N keys y.2).roots.take s.n := by
  simp only [take_header, e.mkRoot, e.mkItem]
  refine List.map_congr_left fun l _ => if_ctx_congr Iff.rfl (fun hl => o.tree guard_deal (s, _, y.1, l, _) ?_) fun _ => rfl
  simp only [trees, hy, hp, Option.filter_some, hs, if_true, Option.bind_some, Option.map_some, Option.getD_some]
  exact List.mem_map.2 ⟨l, List.mem_filter.2 ⟨hl.1, by simpa using hl.2⟩, rfl⟩
theorem drop_header {D : Digs ℕ (V L)} {s i prev N keys sh} : let Hd := header D c s i prev N keys sh
    Hd.roots.drop s.n = [root s (prev.length + 1) i (sumName c s i prev N)
      (tree D (Plan.lg s.m) (totalDigs D (totals c (c.weighs s i Hd) s i prev N keys sh)))] := by
  intro Hd
  rw [Ctx.weighs, take_header]
  exact List.drop_left' (by simp [Sid.positions])
theorem roots_on {s i prev N keys sh} (e : Alike c c')
    (e0 : (header (digs p h' h') c' s i prev N keys sh).roots.take s.n = (header (digs p h h) c s i prev N keys sh).roots.take s.n)
    (e1 : let ro := (header (digs p h h) c s i prev N keys sh).roots.take s.n; c'.colW s i prev N ro = c.colW s i prev N ro) :
    let zs := totals c (c.weighs s i (header (digs p h h) c s i prev N keys sh)) s i prev N keys sh
    totals c' (c'.weighs s i (header (digs p h' h') c' s i prev N keys sh)) s i prev N keys sh = zs ∧
      (On h (sumPts p h s zs) h' → (header (digs p h' h') c' s i prev N keys sh).roots = (header (digs p h h) c s i prev N keys sh).roots) := by
  have w : c'.weighs s i (header (digs p h' h') c' s i prev N keys sh) = c.weighs s i (header (digs p h h) c s i prev N keys sh) := by
    rw [Ctx.weighs, e0]; exact e1
  refine ⟨by rw [w, e.totals], fun o => ?_⟩
  rw [← List.take_append_drop s.n (header (digs p h' h') c' s i prev N keys sh).roots, e0, drop_header, w, e.totals, e.sumName,
    sum_on o, ← drop_header, List.take_append_drop]
theorem Front.hs {s st salts y pub} (o : Front p h c x way (.arith (.mulSend s st salts)) h') (e : Alike c c')
    (hy : c.live x s = some y) (hp : c.gate .none x s st 2 = some pub) (hs : (c.actMulSend .none x s st salts).isSome) :
    hsOf (digs p h' h') c' x s st salts y.1 pub = hsOf (digs p h h) c x s st salts y.1 pub := by
  simp only [hsOf, e.colsOn, e.masksOn, e.myPt]
  refine List.map_congr_left fun l hl => congrArg _ (vec_on (o.2 _ ?_))
  simp only [vecPts, vecs, hy, hp, Option.filter_some, hs, if_true, Option.bind_some, Option.map_some, Option.getD_some, List.map_map]
  exact List.mem_map.2 ⟨l, hl, rfl⟩
theorem chain_send {s st salts} : chainPts p h c x (.arith (.mulSend s st salts)) = (((c.live x s).filter fun _ =>
    (c.actMulSend .none x s st salts).isSome).bind fun y => (c.gate .none x s st 2).map fun pub =>
      ptsM h s pub.deals st y.1 (pfOf (digs p h h) c x s st salts y.1 pub)).getD [] := by
  rw [← send_some (D := digs p h h)]
  simp only [chainPts, mulSend]
  rcases c.live x s with _ | y <;> rcases c.gate .none x s st 2 with _ | pub <;> simp only [Option.bind_none, Option.bind_some,
    Option.filter_none, Option.filter_some, Option.isSome_none, Bool.false_eq_true, if_false]
  split <;> rfl
theorem tsOf_on (e : Alike c c') {s st j pub w} : tsOf c' x s st j pub w = tsOf c x s st j pub w := by
  simp only [tsOf, e.colsOn, e.masksOn, e.myPt]
variable (hp : p.Ok)
include hp
attribute [local irreducible] game
local notation "𝔤" => gm p u H τ π
theorem agree (k : Inv p (𝔤 h) h U x) (hU : ∀ y, U y → h' y = h y) (o : On h (actPts p h (𝔤 h) x way b) h') :
    Agree (𝔤 h) (𝔤 h') (digs p h h) (digs p h' h') x way b := by
  have al : Alike (𝔤 h) (𝔤 h') := alike
  have fr : Front p h (𝔤 h) x way b h' := ⟨fun y hy => o y ((mem_actPts ..).2 (.inr (.inl hy))),
    fun y hy => o y ((mem_actPts ..).2 (.inr (.inr (.inr (.inl hy)))))⟩
  have wy : On h (wayPts p h (𝔤 h) x way b) h' := fun y hy => o y ((mem_actPts ..).2 (.inl hy))
  have ch : On h (chainPts p h (𝔤 h) x b) h' := fun y hy => o y (chain_pts hy)
  have R {s y} (e : (𝔤 h).live x s = some y) := (k.ranges (k.live e).1).1
  refine ⟨path_on k wy, stubs_on k wy, summed_on k wy al, fr.key, fr.tree, fun z hz => vec_on (fr.2 _ (List.mem_map.2 ⟨z, hz, rfl⟩)),
    ?_, fun z hz => hd_on hp ((summed_chain z hz).2 ▸ ch), ?_, ?_, ?_, fun s st run j pub pf y n hy hm hf => ?_, ?_⟩
  · rintro s n keys N y prev rfl hy hv hs
    simp only [chainPts, hy, hv, Option.filter_some, hs, if_true, Option.bind_some, Option.map_some, Option.getD_some] at ch
    have hd := hd_on (u := u) (H := H) (τ := τ) (π := π) hp ch
    have e := (roots_on al (fr.positions al hy hv hs) hd.2.1).2 fun z hz => o z (tot_pts (by
      simpa only [totPts, sums, hy, hv, Option.filter_some, hs, if_true, Option.bind_some, Option.map_some, Option.toList_some,
        List.flatMap_cons, List.flatMap_nil, List.append_nil] using hz))
    have e1 := (masked_turned (u := u) (H := H) (τ := τ) (π := π) hp (ch _ List.mem_cons_self)
      (ch _ (List.mem_cons_of_mem _ List.mem_cons_self)) ((𝔤 h).dealTot s y.1 prev N keys y.2)).eq
      (masked_le hp _) fun y hy => ch y (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy))
    have e0 := fr.positions al hy hv hs
    obtain ⟨e2, e3, e4⟩ := hd
    simp only [take_header] at e0 e3
    simp only [header] at e e1 e2 e3 e4 ⊢
    rw [e, e0, e3, al.dealTot, e1, e4, al.dealPt, al.total]
    simp only [e2]
  · rintro s st y pub dg rfl hy hm hd
    simp only [chainPts, hy, hm, hd, Option.bind_some, Option.map_some, Option.getD_some, ptsK, checkOn, mkCheck, Option.elim,
      On, List.forall_mem_cons] at ch
    simp only [checkOn, mkCheck, al.chkOn (digestW_on ch.1), al.shapeOn, al.wires]
    split_ifs at ch ⊢
    · rw [(chk_turned hp ch.1 ch.2.1).eq (chk_le hp (R hy) _ _) ch.2.2]
    · rfl
  · rintro s st js dg rfl hd
    exact digestW_on (ch _ (by simp [chainPts, hd]))
  · rintro s st j pub ⟨_ | dg, hs, ts, v⟩ y rfl hy hf
    · exact chkForms_none hp
    simp only [chainPts, hf, Option.map_some, Option.getD_some, ptsK, Option.elim, On, List.forall_mem_cons] at ch
    exact chkForms_on hp ch.1 ch.2.1 (R hy) ch.2.2
  · have r := Luck.Mul.held_met k.mul n hm hf
    simp only [InM, ptsM, List.forall_mem_cons] at r
    exact ⟨weight_on (hU _ r.1), mulForms_on (hU _ r.1) (hU _ r.2.1) (R hy) fun y hy => hU y (r.2.2 y hy)⟩
  · rintro s st salts y pub rfl hy hv hs
    simp only [chain_send, hy, hv, Option.filter_some, hs, if_true, Option.bind_some, Option.map_some, Option.getD_some, ptsM, pfOf,
      On, List.forall_mem_cons] at ch
    simp only [pfOf, fr.hs al hy hv hs, weight_on ch.1, tsOf_on al, al.shapes, al.wires, al.myPt]
    rw [(mul_turned ch.1 ch.2.1 _).eq (mul_le (R hy) _) ch.2.2]
end Gyre.Async.Hashed.Loc
