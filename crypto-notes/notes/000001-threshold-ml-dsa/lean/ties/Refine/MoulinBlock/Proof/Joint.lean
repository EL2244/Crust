import Refine.MoulinBlock.Proof.JointGame
import Refine.MoulinBlock.Proof.Program.Model
import Refine.MoulinBlock.Witness.Programs
import Refine.MoulinUnaided.Witness.Playable
import Block.Joined.Main
/-! # The code's layout is the model's, and the bounds of the joined game carry over -/
noncomputable section
namespace Refine.MoulinBlock.Joint
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Common.Threshold _root_.Moulin Rust moulin_mpc moulin_block Classical Refine.Feed
open Refine.MoulinUnaided (Setup Words)
open Refine.MoulinUnaided.Wire (Wide calls coinOf)
open _root_.Block.Joined
open _root_.Block.Joined.Layout (placing steps View Placing Kind kindOf)
open _root_.MoulinBlock.Engine (Form Cell Results Heard)
variable {G : Engine.Setup}

theorem reading_ok {α β : Type} (a : α) (d : β) (f : α → β) : reading (ok a) d f = f a := by
  have e : ∃ x, ok a = ok x := ⟨a, rfl⟩
  rw [reading, dif_pos e, ← Result.ok_injective e.choose_spec]
theorem formOf_share (f : Form) : formOf (·.share f) = f :=
  Prod.ext (funext fun v => by simp [formOf, Holder.share, _root_.MoulinBlock.Engine.Form.on, Pi.single_apply])
    (by simp [formOf, Holder.share, _root_.MoulinBlock.Engine.Form.on])
theorem Says.same {α β : Type} {r : Result (α × β)} {a b : α} : Says r a → Says r b → a = b
  | ⟨_, e⟩, ⟨_, e'⟩ => congrArg Prod.fst (Result.ok_injective (e.symm.trans e'))
theorem Says.goes {α ε β : Type} {r : Holder → Result (core.result.Result α ε × β)} {a e} (h : Says (r .coordinator) (.Ok a)) :
    ¬ ∀ i, Says (r i) (.Err e) := fun c => by cases h.same (c .coordinator)
/-- Rounds with no toss and no list, which read as many values as they open. -/
def Trim : _root_.MoulinBlock.Engine.Rounds G (Option Results) → Prop
  | .done _ => True
  | .step a b v k => a = false ∧ b = false ∧
    (∀ h : Heard G, k h = k { h with v := (List.range v.length).map (h.v.getD · 0) }) ∧ ∀ h, Trim (k h)
theorem trim_steps (P : Placing) : ∀ f n (V : View), Trim (steps (G := G) P none f n V)
  | 0, _, _ => trivial
  | f + 1, n, V => by
    rw [Block.Joined.Layout.steps]
    refine ⟨rfl, by simp, fun h => ?_, fun h => ?_⟩
    · have e : V.hear (V.order P n) h.v = V.hear (V.order P n)
          ((List.range ((V.order P n).map (P.form V.k ∘ V.told)).length).map (h.v.getD · 0)) := by
        unfold View.hear
        congr 1
        funext x
        split_ifs with c
        · rw [List.getD_eq_getElem (List.map _ _) _ (by simpa using List.idxOf_lt_length_of_mem c), List.getElem_map, List.getElem_range]
        · rfl
      dsimp only
      rw [← e]
    · dsimp only
      split_ifs
      exacts [trim_steps P f _ _, trivial]
theorem followed_eq [moulin_unaided.Ext] (σ : Setup) {K : Holder → program.BlockProgram → program.Program → Results → Prop}
    (F : _root_.MoulinBlock.Engine.Rounds G (Option Results)) : Trim F → ∀ seen st,
    (∀ h, ∃ s p, st h = ok (s, p) ∧ Follows .block h (K h) F seen s p) → followed σ F st = F := by
  induction F with
  | done o =>
    intro _ seen st H
    rw [followed]
    rcases o with _ | o
    · refine if_pos fun h => ?_
      obtain ⟨s, p, e, f⟩ := H h
      rw [Follows] at f
      obtain ⟨⟨a, x⟩, er, rfl⟩ := spec_imp_exists f
      exact ⟨x, by rw [e, bind_tc_ok, er]⟩
    have all (h) : Says (st h >>= fun x => x.1.stage x.2) (.Ok false) := by
      obtain ⟨s, p, e, f⟩ := H h
      rw [Follows] at f
      obtain ⟨⟨a, x⟩, er, rfl, -⟩ := spec_imp_exists f
      exact ⟨x, by rw [e, bind_tc_ok, er]⟩
    exact (if_neg (Says.goes (all .coordinator))).trans (if_pos all)
  | step a b v k ih =>
    rintro ⟨rfl, rfl, same, trim⟩ seen st H
    have H' (h) : ∃ r x, (st h >>= fun x => x.1.stage x.2) = ok r ∧ r.1 = .Ok true ∧ program.Program.pending r.2.2 = ok x ∧
        Words x.val (v.map h.share) ∧ ∀ (sums : Slice U64) heard, Words sums.val heard.v → heard.v.length = v.length →
          program.Program.receive r.2.2 sums ⦃ p' => Follows .block h (K h) (k heard) (seen ++ v.zip heard.v) r.2.1 p' ⦄ := by
      obtain ⟨s, p, e, f⟩ := H h
      rw [Follows] at f
      obtain ⟨r, er, h1, h2, h3⟩ := spec_imp_exists f
      obtain ⟨x, ex, hx⟩ := spec_imp_exists h2
      exact ⟨r, x, by rw [e, bind_tc_ok, er], h1, ex, hx, h3⟩
    choose r x er h1 ex hx next using H'
    have len (h) : (x h).val.length = v.length := by simpa [nats] using congrArg List.length (hx h)
    have forms : ((List.range v.length).map fun i => formOf fun h => (((x h).val[i]!.val : ℕ) : Fp)) = v := by
      refine List.ext_getElem (by simp) fun i _ hi => ?_
      rw [List.getElem_map, List.getElem_range, ← formOf_share v[i]]
      refine congrArg formOf (funext fun h => ?_)
      have := congrArg (·[i]?) (hx h)
      simp only [nats, List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (len h ▸ hi), Option.map_some,
        Option.some.injEq] at this
      rw [getElem!_pos _ _ (len h ▸ hi), this, ZMod.natCast_zmod_val]
    have on (h) : Says (ok (r h)) (.Ok true) := ⟨(r h).2, by rw [← h1 h]⟩
    rw [followed]
    simp only [er, bind_tc_ok, ex, reading_ok]
    rw [len, forms]
    refine (if_neg (Says.goes (r := fun h => ok (r h)) (on .coordinator))).trans ((if_pos fun h => ⟨on h, _, rfl, hx h⟩).trans ?_)
    congr 1
    · funext heard
      let y := (List.range v.length).map (heard.v.getD · 0)
      have w : Words (σ.hand fun s : Slice U64 => Words s.val y).val y := σ.holds (fun s : Slice U64 => Words s.val y)
        ⟨.from (y.map MoulinUnaided.Prog.wordOf) (by simp [y, ← len .coordinator]), by
          simp [Words, nats, MoulinUnaided.Prog.wordOf_val]⟩
      refine ih heard (trim _) (seen ++ v.zip y) _ fun h => ?_
      obtain ⟨p, ep, hp⟩ := spec_imp_exists (next h _ { heard with v := y } w (by simp [y]))
      exact ⟨_, p, by rw [ep, bind_tc_ok], same heard ▸ hp⟩
theorem block_eq (wide : Wide) [g : Grade] (σ : Setup) (T : Tossing) :
    let L := (placing .block).layout (G := G) .block (_root_.MoulinUnaided.Joined.rowOf g.size) none; blockLayout σ T L = L := by
  intro L
  obtain ⟨t, et, -, A, -⟩ := spec_imp_exists (@Prog.programs (T.ext 0) wide T.crs)
  have A := @Answers.toLaidOut _ (T.ext 0) _ A
  unfold blockLayout
  simp only [et, reading_ok]
  refine _root_.MoulinBlock.Engine.Layout.mk.injEq .. ▸ ⟨decide_eq_true ?_, A.ciphertexts, ?_, rfl, ?_, ?_⟩
  · obtain ⟨-, B, -⟩ := @Prog.built (T.ext 0) _ wide _ et
    have len : t.placement.layout.pairs.val.length = Kind.block.pairs.length := by rw [← B.pairs_eq, List.length_map]
    refine ⟨B.cts_eq ▸ B.small.1, len ▸ B.small.2, fun a ha => ?_, fun r hr => ?_⟩
    · have := B.inside _ (B.pairs_eq ▸ List.mem_map_of_mem ha); have := B.small.1; dsimp only at *; omega
    · rw [len, B.cts_eq]; exact (B.nonempty r hr).2.2
  · rw [show (placing .block).pairs = Kind.block.pairs.map fun p => (.ofNat 656 p.1, .ofNat 656 p.2) from rfl, ← A.pairs, List.map_map]; rfl
  · funext p c
    refine propext (Iff.trans ?_ (Iff.trans (Prog.mem_shownOf (k := .block) (x := (p, c))) ?_))
    · rw [Prog.shownOf, ← A.shown, List.mem_flatMap, A.ciphertexts]
      exact exists_congr fun r => and_congr_right fun _ => by rw [List.mem_range'_1, place]; dsimp only; omega
    · simp only [shownSlots, List.mem_filter, decide_eq_true_eq]
      exact ⟨And.right, fun h => ⟨List.pair_mem_product.2 ⟨List.mem_finRange _, List.mem_finRange _⟩, h⟩⟩
  · funext cells u y
    let _ := T.ext y
    have e : L.run cells u y = rounds G (_root_.MoulinUnaided.Joined.rowOf g.size) cells y :=
      if_congr Iff.rfl (Runs.steps_toss _ _ _ _ (Prog.view₀ .block _ cells y) rfl) rfl
    have key (h) : started σ T cells h ⦃ x => match x.1 with
        | .Err a => a = .OpenedValue ∧ L.run cells u y = .done none
        | .Ok s => L.run cells u y ≠ .done none ∧ ∃ K, Follows .block h K (L.run cells u y) (first .block cells) s x.2 ⦄ := by
      obtain ⟨t, et, -, -, P⟩ := spec_imp_exists (Prog.programs wide T.crs)
      unfold started
      rw [et, bind_tc_ok]
      refine spec_bind (P G _ (_root_.MoulinUnaided.Joined.rowOf g.size) ⟨g.size, Code.params_are σ, by cases g.size <;> exact ⟨rfl, rfl⟩⟩ h _
        (σ.holds _ (Prog.programsMet.2.1 h cells).1)) fun p hp => ?_
      refine spec_bind (hp.2 _ _ cells (σ.holds (fun x : Slice U64 × Slice U64 => Products .block h x.1 x.2 cells)
        (let ⟨a, b, c⟩ := (Prog.programsMet.2.1 h cells).2; ⟨(a, b), c⟩))) fun p hp => spec_mono (hp T.toss) ?_
      rw [T.gives, e]
      rintro ⟨_ | _, _⟩ hx
      exacts [⟨hx.1, _, hx.2⟩, hx]
    by_cases z : L.run cells u y = .done none
    · refine (if_pos fun h => ?_).trans z.symm
      obtain ⟨⟨_ | _, p⟩, ex, hx⟩ := spec_imp_exists (key h)
      exacts [absurd z hx.1, ⟨p, hx.1 ▸ ex⟩]
    have all (h) : ∃ K s p, started σ T cells h = ok (.Ok s, p) ∧ Follows .block h K (L.run cells u y) (first .block cells) s p := by
      obtain ⟨⟨_ | _, p⟩, ex, hx⟩ := spec_imp_exists (key h)
      exacts [let ⟨K, f⟩ := hx.2; ⟨K, _, p, ex, f⟩, absurd hx.2 z]
    choose K s p es f using all
    refine (if_neg (Says.goes ⟨_, es .coordinator⟩)).trans <| followed_eq σ (K := K) _ ?_ (first .block cells) _ fun h => ⟨s h, p h, by rw [es, bind_tc_ok], f h⟩
    show Trim (if _ then _ else _)
    split_ifs
    exacts [trim_steps _ _ _ _, trivial]
theorem layout_eq (wide : Wide) [Grade] (σ T Z C R) (t : Job Z C R) : layoutOf σ T t = layout t := by
  obtain ⟨k⟩ := t
  cases k <;> first | rfl | exact block_eq wide σ T
theorem never_stray (P : Placing) : ∀ f n (V : View), ¬ Leads (steps (G := G) P none f n V) ⟨[], []⟩
  | 0, _, V => fun e => by
    have := congrArg (·.held.length) (Option.some.inj e)
    simp only [View.outs, _root_.MoulinUnaided.Layout.listed, List.length_ofFn, List.length_nil] at this
    exact @Fintype.card_ne_zero Block.Joined.Layout.Out _ ⟨.mt 0⟩ this
  | f + 1, n, V => by
    rw [Block.Joined.Layout.steps]
    rintro ⟨y, -, e⟩
    dsimp only at e
    split_ifs at e
    exacts [never_stray P f _ _ e, nomatch e]
theorem sameLayout : SameLayout := ⟨fun wide _ => layout_eq wide, fun G r x y e => by
  change Leads (if _ then _ else _) _ at e
  split_ifs at e
  exacts [never_stray _ _ _ _ e, nomatch e]⟩
theorem sameGame : SameGame := fun wide _ σ T Q Z C R n A ok => forged_same σ T Q ok (funext (layout_eq wide σ T Z C R)) n A
theorem bounded_of (wide : Wide) [Grade] {N l} (h : Secure N l) : Bounded N l := fun σ T Q Z C R n A α k M c a a' few =>
  sameGame wide σ T Q Z C R n A c.1 ▸ h Q Z C R n A α k M c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 a a' c.2.2.2.2.2.1 c.2.2.2.2.2.2 few
theorem figured_of (wide : Wide) [Grade] {N κ e r f d} (h : Block.Joined.InNumbers N κ e r f d) : Figured N κ e r f d :=
  fun σ T Q Z C R n A k M c a a' few => sameGame wide σ T Q Z C R n A c.1 ▸
    h Q Z C R n A k M c.2.1 a a' c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2.1 c.2.2.2.2.2.2 few
theorem carried : Carried := fun w =>
  have s := joined_secure; have f := joined_numbers
  ⟨⟨⟨@bounded_of w ⟨.small⟩ _ _ s.1.1, @bounded_of w ⟨.small⟩ _ _ s.1.2⟩, @bounded_of w ⟨.large⟩ _ _ s.2.1, @bounded_of w ⟨.large⟩ _ _ s.2.2⟩,
    ⟨@figured_of w ⟨.small⟩ _ _ _ _ _ _ f.1.1, @figured_of w ⟨.small⟩ _ _ _ _ _ _ f.1.2⟩,
    @figured_of w ⟨.large⟩ _ _ _ _ _ _ f.2.1, @figured_of w ⟨.large⟩ _ _ _ _ _ _ f.2.2⟩
end Refine.MoulinBlock.Joint
