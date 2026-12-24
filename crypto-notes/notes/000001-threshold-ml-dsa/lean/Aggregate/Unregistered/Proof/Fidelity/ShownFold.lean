import Aggregate.Circuit.Proof.Fidelity.ShownFold
import Aggregate.Unregistered.Proof.Fidelity.ShownChain
import Aggregate.Unregistered.Proof.Fidelity.ShownRead
import Aggregate.Unregistered.Statement.Fidelity.Outer
open Aggregate.Circuit.Unregistered.Gm Aggregate.Iop.ClaimFold Aggregate.Iop.Fidelity.Any Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Fields

open Classical Finset
open Aggregate.Circuit.Unregistered.KDefine (Entry GameK RulesK yK)

namespace Aggregate.Iop.Fidelity.Shown.Any

open Aggregate.Iop.Oracle Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Walk
open Aggregate.Iop.WalkGame hiding entries
open Aggregate.Iop.Fidelity.Ran (num e4 entries started)
open Aggregate.Iop.Fidelity.Ran.Any (sizes Forces)
open Aggregate.Iop.InnerGame (Labels proofTree)
open Aggregate.Iop.InnerGame.Any (Head Reader IsC0 trees reading wordOfCell boundaryAt firstBoundary)
open Aggregate.Iop.FoldGame.Any (caps foldGame foldFrame muWords Tested)
open Aggregate.Iop.Events (Hashed digOf)
open Aggregate.Circuit.Unregistered.Gm (claimK)
open Aggregate.Iop.Fields (K E4)

variable {β : Type} {ys : List (System β)} {d : Doms} {D : Compressed.DB (Cell sorts) sorts.Val}

noncomputable abbrev foldOf (p : Play β) (L : ℕ → InnerK E4) : FoldGame.Any.Fold sorts E4 :=
  ⟨p.y.pinned, L⟩

structure Got (p : Play β) (c : ℕ) (l : Any.InnerRows Q β) (L : InnerK E4) : Prop where
  hashed : l.hashed.map (vk p.σ) =
    p.y.kind.pre.map Fields.word ++ (l.hashed.drop p.y.kind.pre.length).map (vk p.σ)
  forces : Forces (unit p.u) p.y.kind.cls p.y.kind.clearAt p.y.kind.steps p.y.pinned.MU p.y.pinned.M
    p.y.pinned.Cz p.y.pinned.key (fun i => vk p.σ (l.own.getD i [])) (fun i => vk p.σ (Any.tableSalt ops p.ts i))
    ((l.hashed.drop p.y.kind.pre.length).map (vk p.σ)) (p.σ (stmt (p.y.dims.payload + 23 * c)))
    (said p.σ (p.y.dims.payload + 23 * c + 1) 7) { p.y.ran (unit p.u) p.σ l.left with left := L }
  own : l.own.map (vk p.σ) = said p.σ (p.y.dims.payload + 23 * c + 8) 7
  root : ∀ i < 7, hashK (unit p.u) (fun i => Fields.word (p.ts.getD i 0)) 0x1d (l.hashed.map (vk p.σ)) i =
    p.σ (stmt (9 + i))
  point : L.cw 0 = Fold.el limbs embAlg (said p.σ (p.y.dims.payload + 23 * c + 15) 4) ∧
    L.Pv = Fold.el limbs embAlg (said p.σ (p.y.dims.payload + 23 * c + 19) 4)

theorem stated_eq (u : (ℕ → K) → ℕ → K) (σ : ℕ → K) (i : ℕ) :
    embAlg (Any.stated (unit u) σ i) = Fold.el limbs embAlg (said σ i 4) := by
  have e (v : ℕ) : vk σ (var (unit u).O v) = σ v := vk_eq (ev_var v)
  rw [Any.stated, ev_joined _ (by simp) fun a ha => by
    obtain ⟨l, -, rfl⟩ := List.mem_map.1 ha
    rw [IsWord, e, ev_var], List.map_map]
  simp only [Function.comp_def, e]
  exact el_unit u _

theorem flat_six {α γ : Type} (f : α → List γ) (ls : List α) (h : ∀ l ∈ ls, (f l).length = 6) :
    (ls.flatMap f).length = 6 * ls.length ∧ ∀ c l, ls[c]? = some l → ∀ i < 6,
      (ls.flatMap f)[6 * c + i]? = (f l)[i]? := by
  induction ls with
  | nil => simp
  | cons a ls ih =>
    have ha := h a List.mem_cons_self
    obtain ⟨i1, i2⟩ := ih fun l hl => h l (List.mem_cons_of_mem _ hl)
    rw [List.flatMap_cons]
    refine ⟨by rw [List.length_append, ha, i1, List.length_cons]; omega, fun c l hl i hi => ?_⟩
    cases c with
    | zero =>
      obtain rfl : a = l := by simpa using hl
      simp [List.getElem?_append_left (ha ▸ hi)]
    | succ c =>
      rw [List.getElem?_append_right (by omega), ha, show 6 * (c + 1) + i - 6 = 6 * c + i by omega]
      exact i2 c l (by simpa using hl) i hi

theorem claim_six {E : Type} [Field E] (MU M Cz ln c c' : ℕ) (L : InnerK E) {i : ℕ} (hi : i < 6) :
    claimK MU M Cz ln c L i = claimK MU M Cz ln c' L i := by
  unfold claimK
  split_ifs <;> first | rfl | omega

def OuterAt {α : Type} (X : Model K Q) (σ : ℕ → K) (ts : List ℕ) (D : Dims)
    (Φ : ℕ → (own digest com : List (Lc Q)) → Lc Q → Left Q β → Prop)
    (Ψ : Lc Q → List (Lc Q) → List (Claim Q) → α → Prop) (r : List (Any.InnerRows Q β) × α) : Prop :=
  σ (stmt 1) = X.wd 65535 ∧ r.1.length = D.k ∧ (∀ c l, r.1[c]? = some l → Inner9Ok X σ ts D Φ c l) ∧
    ∃ level key, Hold σ [level] [X.wd 65535] ∧ Hold σ key (said σ 2 7) ∧ Ψ level key (Any.foldClaims r.1) r.2

theorem outer_at (hO : Any.Outer9Stmt) {α : Type} {X : Model K Q} {σ : ℕ → K} (ts : List ℕ) (D : Dims)
    (verify : ℕ → (own digest com : List (Lc Q)) → Lc Q → M Q (Left Q β))
    (fold : Lc Q → List (Lc Q) → List (Claim Q) → M Q α) (Φ Ψ)
    (hv : ∀ j own dg cm s, Spec X σ (verify j own dg cm s) (Φ j own dg cm s))
    (hf : ∀ level key claims, Spec X σ (fold level key claims) (Ψ level key claims))
    (g : Good X σ (Any.outerRows X.O ts D verify fold {}).2) : OuterAt X σ ts D Φ Ψ (Any.outerRows X.O ts D verify fold {}).1 :=
  hO K Q X σ α β ts D verify fold Φ Ψ hv hf g

theorem got_all (hO : Any.Outer9Stmt) {p : Play β} (hF : p.y.Forced) (hS : Tested p.y.pinned)
    (hts : ∀ x ∈ p.ts, x < 2 ^ 64) (hM : Meets ys p) :
    ∃ L : ℕ → InnerK E4, (∀ c < p.y.pinned.k, ∃ l ∈ (p.y.whole p.ts).1.1[c]?, Got p c l (L c)) ∧
      Fold.Folds (unit p.u) embAlg p.y.pinned.MU p.y.pinned.M p.y.pinned.Cz p.y.pinned.S
        (fun i => p.σ (stmt (16 + i))) (Fields.word 65535) (List.ofFn p.y.pinned.name)
        (foldOf p L).P (foldOf p L).v
        (Fold.acc (unit p.u) embAlg p.σ (p.y.pinned.MU + p.y.pinned.M + 6))
        (view (unit p.u) p.σ (p.y.whole p.ts).1.2) := by
  have H : OuterAt (unit p.u) p.σ p.ts p.y.dims _ _ (p.y.whole p.ts).1 := outer_at hO (X := unit p.u)
    p.ts p.y.dims (fun _ => p.y.verify p.ts) (Fold.fold ops p.y.stack p.y.pinned.Cz) _ _
    (fun _ own dg cm cnt => hF p.u p.σ p.ts own dg cm cnt)
    (fun level key claims => Fold.fold_all.1 K Q E4 (unit p.u) embAlg p.σ _ _ _ level key claims
      wd_zero) hM.good
  generalize (p.y.whole p.ts).1 = r at H ⊢
  obtain ⟨outs, t⟩ := r
  obtain ⟨-, hk, hl, level, key, hlv, hkey, -, -, -, -, hfold⟩ := H
  change outs.length = p.y.pinned.k at hk
  dsimp only at hl hfold ⊢
  have hf := hfold p.y.pinned.S hS.2.2.2.2.2.2
  clear hfold
  have each : ∀ c, ∃ L : InnerK E4, ∀ l, outs[c]? = some l → Got p c l L ∧
      l.left.claims.length = 6 ∧ ∀ i < 6, ∃ x ∈ l.left.claims[i]?,
        x.1.map (Walk.val embAlg p.σ) = List.ofFn (claimK p.y.pinned.MU p.y.pinned.M p.y.pinned.Cz
          p.y.pinned.ln c L i).1 ∧ Walk.val embAlg p.σ x.2 = (claimK p.y.pinned.MU p.y.pinned.M
          p.y.pinned.Cz p.y.pinned.ln c L i).2 := by
    intro c
    rcases hc : outs[c]? with _ | l
    · exact ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, fun _ h => by cases h⟩
    obtain ⟨com, -, h2, h4, h5, h8, h6, h7, p1, p2⟩ := hl c l hc
    have e2 := h2.vk
    have e5 := h5.vk
    have e8 := h8.vk
    have ec : (l.hashed.drop p.y.kind.pre.length).map (vk p.σ) = com := by
      rw [List.map_drop, e2]; exact List.drop_left' (List.length_map _)
    obtain ⟨L, a1, a2, a3, a4, a5⟩ := h6 hts (by simpa [said] using congrArg List.length e8)
      (by simpa [said] using congrArg List.length e5) fun a ha => by
      simp only [List.mem_append] at ha
      rcases ha with ((ha | ha) | ha) | ha
      exacts [hold_word h8 a ha, hold_word h5 a ha, hold_word h2 a (List.mem_of_mem_drop ha), hold_word h4 a ha]
    rw [show vk p.σ l.count = _ from (List.cons.inj h4.vk).1, e5] at a5
    have l5 : l.left.claims.length = 6 := by simpa using congrArg List.length a1
    refine ⟨L, fun l' h => ?_⟩
    obtain rfl := Option.some.inj h
    refine ⟨⟨ec ▸ e2, a5, e8, e2 ▸ h7, ?_, ?_⟩, l5, fun i hi => ?_⟩
    · rw [← (at_of_map a3).2 0 (by norm_num), p1, stated_eq]
    · rw [← a4, Walk.val, p2, stated_eq]
    · have := congrArg (fun l => l[i]?) a1
      simp only [List.getElem?_map, List.getElem?_range hi, Option.map_some,
        List.getElem?_eq_getElem (l5 ▸ hi : i < l.left.claims.length), Option.some.injEq,
        Prod.mk.injEq] at this
      rw [claim_six _ _ _ _ c 0 L hi]
      exact ⟨l.left.claims[i]'(l5 ▸ hi), by rw [Option.mem_def, List.getElem?_eq_getElem], this⟩
  choose L hL using each
  obtain ⟨o1, o2⟩ := flat_six (fun x : Any.InnerRows Q β => x.left.claims) outs fun l hl' => by
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hl'
    exact (hL i l hi).2.1
  refine ⟨L, fun c hc => ⟨outs[c]'(hk ▸ hc), by simp, (hL c _ (by simp)).1⟩, ?_⟩
  have el : vk p.σ level = Fields.word 65535 := (List.cons.inj hlv.vk).1
  rw [hkey.vk, hM.key, el] at hf
  refine folds_cast (J' := 6 * p.y.pinned.k) (o1.trans (by rw [hk])) (fun j => ?_) hf
  have hj : j.1 < 6 * outs.length := o1 ▸ j.2
  have hc : outs[j.1 / 6]? = some (outs[j.1 / 6]'(by omega)) := by simp
  obtain ⟨x, hx, e1, e2⟩ := (hL _ _ hc).2.2 (j.1 % 6) (by omega)
  have e := o2 _ _ hc (j.1 % 6) (by omega)
  rw [Nat.div_add_mod] at e
  have ex : (Any.foldClaims outs)[j] = x :=
    Option.some.inj ((List.getElem?_eq_getElem j.2).symm.trans (e.trans hx))
  have key := at_of_ofFn e1
  subst ex
  exact ⟨funext key, e2⟩

theorem opening_eq (ok : Ok ys d) {p : Play β} {L : ℕ → InnerK E4} {m : sorts.Msg}
    (h : Opens ys m (foldOf p L)) : ∃ L', (foldReader ys).opening m =
      some ⟨6 * p.y.pinned.k, p.y.pinned.name, L'⟩ ∧
      (foldOf p L').P = (foldOf p L).P ∧ (foldOf p L').v = (foldOf p L).v := by
  have ex : ∃ f, Opens ys m f := ⟨_, h⟩
  have hs := ex.choose_spec
  simp only [foldReader, dif_pos ex]
  generalize ex.choose = f at hs ⊢
  obtain ⟨tp, L'⟩ := f
  obtain ⟨a1, ls, a3, a4⟩ := hs
  obtain ⟨b1, ls', b3, b4⟩ := h
  have e := a4.symm.trans b4
  obtain rfl : p.y.pinned = tp := by
    obtain ⟨y, hy, e1⟩ := List.mem_map.1 a1
    obtain ⟨y', hy', e2⟩ := List.mem_map.1 b1
    have one (j : K) (name : sorts.Dig) (ps) (i : Fin 7) := name_of j name [] 7 ps i
    simp only [List.append_nil] at one
    have : tp.name = p.y.pinned.name := funext fun i =>
      (one _ _ _ i).symm.trans ((congrArg (fun l => (l.headD []).getD (i + 1) 0) e).trans (one _ _ _ i))
    exact e2.symm.trans ((ok.keys y' hy' y hy (by rw [e1, e2]; exact this.symm)).trans e1)
  have e' := congrArg List.flatten (fill_inj (by rw [List.map_append, List.map_append, pieces_len a3 b3]) e)
  rw [List.flatten_append, List.flatten_append, chunks_flat (by norm_num) _ _ (by simp), List.cons_append,
    List.cons_append] at e'
  obtain ⟨-, c2, c3⟩ := (Fold.fold_all.2.2.2 K Q E4 limbs embAlg _ _ _ _ _ _ ls ls' _ _ a3 b3 rfl).1
    (List.cons.inj e').2
  exact ⟨L', rfl, c2, c3⟩

theorem todo_length {T : Sorts} {E : Type} [Field E] {F : FoldGame.Any.Reader T E} (f : FoldGame.Any.Fold T E) :
    ∀ (ch : Chain T) (vals : List (Option T.Val)) (e : E),
    (FoldGame.Any.state F f ch vals e).todo.length = (order f.MU f.M f.Cz).length - ch.round
  | .first _, _, _ => rfl
  | .next ch _ m, vals, e => by
    have ih := todo_length (F := F) f ch vals.tail ((vals.headD none).elim 0 F.draw)
    simp only [FoldGame.Any.state, Chain.round]
    generalize FoldGame.Any.state F f ch vals.tail ((vals.headD none).elim 0 F.draw) = s at ih ⊢
    obtain ⟨γ, todo, Q, c⟩ := s
    cases todo with
    | nil => simp only [List.length_nil] at ih ⊢; omega
    | cons x xs => simp only [List.length_cons] at ih ⊢; omega

theorem fold_shown (hO : Any.Outer9Stmt) (hcells : Fold.Any.CellsStmt) (ok : Ok ys d) {p : Play β}
    (hR : Ruled ys d D p) (hM : Meets ys p) (hC : Recorded d D p) : ∃ L L' : ℕ → InnerK E4,
      (∀ c < p.y.pinned.k, ∃ l ∈ (p.y.whole p.ts).1.1[c]?, Got p c l (L c)) ∧
      Folded ys d D p.fold (foldOf p L') (Fold.acc (unit p.u) embAlg p.σ (p.y.pinned.MU + p.y.pinned.M + 6)) ∧
      (foldOf p L').P = (foldOf p L).P ∧ (foldOf p L').v = (foldOf p L).v := by
  obtain ⟨hS, -, -, -, hF⟩ := ok.systems _ hR.system.1
  obtain ⟨L, hL, hf⟩ := got_all hO hF hS hR.system.2.2 hM
  obtain ⟨-, -, -, -, hl, ha⟩ := hC
  generalize view (unit p.u) p.σ (p.y.whole p.ts).1.2 = m at hf hl
  obtain ⟨-, s2, s3⟩ := lists_start hl
  obtain ⟨ls, rs, a1, -, a3, a4⟩ := (hcells K Q E4 (unit p.u) embAlg sorts (foldOf p L) _ _ _
    _ m hf).1
  obtain ⟨L', o1, o2, o3⟩ := opening_eq ok (p := p) (L := L) (m := p.fold.start.msg)
    ⟨List.mem_map_of_mem hR.system.1, ls, a1, by
      rw [a4, List.getLast?_concat, Option.map_some, Option.some.injEq] at s3
      rw [← s3, List.map_reverse, List.reverse_reverse, List.length_ofFn]; rfl⟩
  have hf' := hf
  rw [← o2, ← o3] at hf'
  have := (hcells K Q E4 (unit p.u) embAlg sorts (foldOf p L') _ _ _ _ m hf').2
    (foldReader ys) D p.fold (by
      rw [word_level, iv_congr (said_wide hM.salt)]
      exact lists_carries hl ha (by rw [a4, List.dropLast_concat]; exact a3))
  obtain ⟨v, hv, -⟩ := ha _ (self_mem_prefixes _)
  refine ⟨L, L', hL, ⟨fun h => h ?_, ⟨s2, List.mem_map_of_mem hR.system.1, o1⟩, hl.linked ha fun _ => rfl, v, hv,
    List.eq_nil_of_length_eq_zero (by rw [todo_length, this.1, Nat.sub_self]), this.1, this.2 v hv⟩, o2, o3⟩
  change (kindOf ys p.fold.start).map _ = none
  rw [Option.map_eq_none_iff, kindOf, List.find?_eq_none]
  intro k hk hd
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hk
  obtain ⟨-, -, t1, t2, -⟩ := (ok.systems y hy).2.2.2.1
  exact t2 (limb_words.2.2.2.2.1 (show _ < 2 ^ 64 by omega) (show _ < 2 ^ 64 by norm_num)
    ((of_decide_eq_true hd).1.symm.trans s2))

theorem Folded.miss (ok : Ok ys d) {ch f acc} (h : Folded ys d D ch f acc) (ht : ClaimFold.Holds f.g acc)
    (hj : ∃ j, ¬ ClaimFold.Holds f.g (f.P j, f.v j)) : FoldGame.Any.Miss (foldReader ys) (game ys d) D := by
  obtain ⟨hl, had, hlink, u, hu, h0, hr, hQ, hlast⟩ := h
  have hf : (foldReader ys).fold ch.start = some f := FoldGame.Any.fold_of_admits (fold_ok_game ok).keys had
  have hptr : (foldGame (foldReader ys) (game ys d)).frame.msgPtrs ch.start = [] := if_neg hl
  have link : ∀ {c : Chain sorts}, (frame d).Linked D c → (game ys d).frame.Linked D c := by
    intro c hc
    induction c with
    | first _ => trivial
    | next c k m ih => exact ⟨ih hc.1, hc.2⟩
  refine .inr ⟨⟨ch, [], fun _ => default, fun _ => none⟩, ⟨⟨FoldGame.Any.linked_iff.2 (link hlink),
    (if_neg hl).mpr ⟨_, hf, hr.le⟩, ⟨(congrArg List.length hptr).symm, fun _ _ h => by cases h⟩, fun h => (hl h).elim,
    fun _ _ h => by cases h⟩, ⟨(congrArg List.length hptr).symm, fun _ _ h => by cases h⟩, u, hu,
    (if_neg hl).mpr ⟨_, had, h0, _, hlast, hQ ▸ ht⟩⟩, (if_neg hl).mpr ⟨_, had, hj⟩⟩

end Aggregate.Iop.Fidelity.Shown.Any
