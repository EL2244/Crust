import Aggregate.Flat.Proof.Hashed.Live
import Aggregate.Flat.Proof.Hashed.Play
open Aggregate.Iop

/-! # A whole honest proof: the first message, two parts of rounds, and the key -/

noncomputable section
namespace Aggregate.Flat3
open Classical Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.CompileOuter Aggregate.Iop.WordReading Aggregate.Circuit.Rounds Aggregate.Outer Aggregate.Hashed
open Common (NoDraw Prog)
open Aggregate.Reader (Nw cut NoSend)

/-- The chance that a search fails. -/
def miss (g : ℕ) : ℚ := if g = 0 then 1 / 2 ^ 64 else 1 / 2 ^ 46
theorem odds_ok {g : ℕ} (h : g < 512) : 0 ≤ oddsQ g ∧ (1 - (oddsQ g : ℝ)) ^ triesOf g ≤ miss g := by
  unfold oddsQ triesOf miss
  split_ifs
  · norm_num
  have : 128 ≤ eighths (g / 64) ∧ eighths (g / 64) ≤ 256 := (by decide : ∀ e < 8, 128 ≤ eighths e ∧ eighths e ≤ 256) _ (by omega)
  obtain ⟨a, b⟩ : (128 : ℝ) ≤ eighths (g / 64) ∧ (eighths (g / 64) : ℝ) ≤ 256 := by exact_mod_cast this
  have one : (1 : ℝ) ≤ 2 ^ (g % 64) := one_le_pow₀ one_le_two
  refine ⟨by unfold Iop.pass; positivity, ?_⟩
  simp only [Iop.pass, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_one]
  refine pow_small (by positivity) ((div_le_one (by positivity)).2 (by rw [pow_add]; nlinarith)) ?_
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  push_cast
  rw [pow_add, pow_add]
  nlinarith

variable [F : Frame] {A B : Type}

/-! ## The check draws no coins -/

/-- The step draws no coins. -/
def Dry (a : Act A) : Prop := ∀ t, NoDraw (a t)
theorem Dry.bind {a : Act A} {f : A → Act B} (ha : Dry a) (hf : ∀ x, Dry (f x)) : Dry (a >>= f) := fun t =>
  noDraw_bind (f := fun r : Option (A × Tx) => r.elim (.ret none) fun x => f x.1 x.2) (fun | none => trivial | some _ => hf _ _) (ha t)
theorem dry_pure (x : A) : Dry (pure x : Act A) := fun _ => trivial
theorem dry_absorb (w : List Word) : Dry (absorb w) := fun _ => trivial
theorem dry_hint (n : ℕ) : Dry (hint n) := fun _ => trivial
theorem dry_need (p : Prop) : Dry (need p) := fun _ => by unfold need; split <;> trivial
theorem dry_recv (n : ℕ) : Dry (recv n) := (dry_hint n).bind fun w => (dry_absorb w).bind fun _ => dry_pure w
theorem dry_mapM {f : A → Act B} (h : ∀ x, Dry (f x)) (l : List A) : Dry (l.mapM f) := by
  have go : ∀ (l : List A) acc, Dry (List.mapM.loop f l acc) := fun l => by
    induction l with
    | nil => exact fun _ _ => trivial
    | cons a l ih => exact fun _ => (h a).bind fun _ => ih _
  exact go l []
theorem dry_climb (tree depth rows root) : Dry (climb tree depth rows root) := by
  have go : ∀ (l : List ℕ) known, Dry (l.foldlM (fun known h => paired known >>= fun out => out.mapM (hashNode tree h)) known) :=
    fun l => by
      induction l with
      | nil => exact fun _ _ => trivial
      | cons h l ih =>
        exact fun known => (Dry.bind (fun t => by obtain ⟨o, e⟩ := quiet_paired known t; rw [e]; trivial)
          fun _ => dry_mapM (f := hashNode tree h) (fun _ _ _ => trivial) _).bind ih
  exact (dry_mapM (f := hashLeaf tree) (fun _ _ _ => trivial) _).bind fun _ => (go _ _).bind fun _ => dry_need _
theorem dry_draws {C : Type} (g : ℕ) (d : Decode C) : Dry (draws g d) :=
  (dry_recv _).bind fun _ t => by split; exacts [fun _ => trivial, trivial]
theorem dry_on {p : Plan} {next : A → (ℕ → Dig) → Act B} (h : ∀ a r, Dry (next a r)) (q : Iop F.Row A) (ss gs roots) :
    Dry (playOn p next q ss gs roots) := by
  fun_induction playOn p next q ss gs roots
  case case1 o _ _ _ => cases o; exacts [fun _ => trivial, h _ _]
  case case2 ih =>
    exact (dry_mapM (fun _ => (dry_hint _).bind fun _ => dry_pure _) _).bind fun _ => (dry_climb _ _ _ _).bind fun _ => ih _
  case case3 ih => exact (dry_recv _).bind ih
  case case5 ih => exact (dry_recv _).bind ih
  case case7 ih => exact (dry_draws _ _).bind ih
  all_goals exact fun _ => trivial

/-! ## The interpreter with what follows it -/

theorem act_assoc {C : Type} (a : Act A) (f : A → Act B) (g : B → Act C) : a >>= f >>= g = a >>= fun x => f x >>= g :=
  funext fun t => (bind_assoc (m := Calls) (a t) _ _).trans (congrArg _ (funext fun | none => rfl | some _ => rfl))
theorem on_bind {C : Type} {p : Plan} {next : A → (ℕ → Dig) → Act B} (f : B → Act C) (q : Iop F.Row A) (ss gs roots) :
    playOn p next q ss gs roots >>= f = playOn p (fun a r => next a r >>= f) q ss gs roots := by
  fun_induction playOn p next q ss gs roots
  case case1 o _ _ _ => rw [playOn]; cases o <;> rfl
  case case2 ih => simp only [playOn, act_assoc, ih]
  case case3 ih => simp only [playOn, dite_true, act_assoc, ih]
  case case5 ih => simp only [playOn, dite_true, act_assoc, ih]
  case case7 ih => simp only [playOn, dite_true, act_assoc, ih]
  case case4 h => rw [playOn, dif_neg h]; rfl
  case case6 h => rw [playOn, dif_neg h]; rfl
  case case8 h => rw [playOn, dif_neg h]; rfl
  case case9 => rw [playOn] <;> first | rfl | assumption
/-- Rounds with no commitment hand on the roots that they were given. -/
theorem on_after {p : Plan} {next : A → (ℕ → Dig) → Act B} {roots} : ∀ (P : Prot A) {ss gs},
    FollowsQ (Row := F.Row) (.after P fun a => .done (some a)) ss →
    playOn p (fun a _ => next a roots) (.after P fun a => .done (some a)) ss gs roots =
      playOn p next (.after P fun a => .done (some a)) ss gs roots
  | .done none, _, _, _ => by simp only [Iop.after, playOn]
  | .done (some _), _, _, _ => by simp only [Iop.after, playOn]
  | .send _ c, _, _, h => by
    obtain ⟨d, ss, rfl, -, h⟩ := fq_send h
    simp only [Iop.after, on_send, on_after (c _) (h _)]
  | .chal _ _ c, _, gs, h => by
    obtain ⟨d, ss, rfl, -, h⟩ := fq_chal h
    cases gs <;> simp only [Iop.after, on_none, on_chal, on_after (c _) (h _)]

/-! ## Both parts -/

/-- A check in two parts: the plan of its trees, the parts with their steps and grinding values, the words that are
absorbed between them, the tree whose root is in the first message, and the roots that this message gives. -/
structure Parts (A : Type) where
  p : Plan
  q : Iop F.Row A
  k : A → Iop F.Row Unit
  (ss ss' : List Step)
  (gs gs' : List ℕ)
  ab : A → List Word
  i : ℕ
  roots : List Word → ℕ → Dig

namespace Parts
variable (X : Parts A)
/-- The check after the known words. -/
def check : Act Unit := recv (4 + F.hw) >>= fun m => playOn X.p (fun a roots => absorb (X.ab a) >>= fun _ =>
  playOn X.p (fun _ _ t => need (t.rest = []) t) (X.k a) X.ss' X.gs' roots) X.q X.ss X.gs (X.roots m)
/-- The honest prover. -/
def prover (st : Hst) : HPlan (Cell Srt) Val (List Word) :=
  treePlan id (F.tree X.i) (X.p.depth X.i) (st.rows X.i) fun dg =>
    let w := List.replicate 4 0 ++ List.ofFn (dg (X.p.depth X.i) 0)
    (hplay X.p oddsQ X.k X.gs' (fun a st => hplay X.p oddsQ (fun u => .done (some u)) [] (fun _ _ => .done (some []))
      (X.k a) X.ss' X.gs' (st.say (X.ab a))) X.q X.ss X.gs
      ⟨st.link.say w, Function.update st.rows X.i (st.rows X.i), X.roots w, Function.update st.dgs X.i dg⟩).mapOut (w ++ ·)
/-- What the proofs read of the parts. -/
structure Ok : Prop where
  small : X.p.Small
  first : X.i < X.p.trees ∧ X.p.round X.i = 0
  follows : FollowsQ X.q X.ss ∧ ∀ a, FollowsQ (X.k a) X.ss'
  keeps : X.p.Keeps (andThen X.q X.k) 0 (X.i + 1) 0
  fit : AllFit 8192 208 (X.ss ++ X.ss')
  single : Single X.ss ∧ Single X.ss' ∧ NoSend X.ss ∧ NoSend X.ss'
  counts : X.gs.length = rounds X.ss ∧ X.gs'.length = rounds X.ss' ∧ rounds X.ss + rounds X.ss' < 2 ^ 16
  grinds : ∀ g ∈ X.gs ++ X.gs', g < 512 ∧ g % 64 ≤ 57
  short : ∀ a, (X.ab a).length ≤ 8192
  root : ∀ w, X.roots w X.i = fun j : Fin F.hw => w.getD (4 + j) 0

variable {X} (h : X.Ok) {st : Hst}
theorem dry : Dry X.check := (dry_recv _).bind fun _ => dry_on (fun _ _ => (dry_absorb _).bind fun _ =>
  dry_on (fun _ _ t => dry_need _ t) _ _ _ _) _ _ _ _
include h
theorem risk (hs : SurvQ X.p (fun _ => True) (andThen X.q X.k) st.rows ((X.gs ++ X.gs').map oddsQ)) :
    (X.prover st).Risk (((X.gs ++ X.gs').map miss).sum : ℚ) := by
  have fit := allFit_append.1 h.fit
  have pos (g) : (0 : ℝ) ≤ miss g := by unfold miss; split <;> norm_num
  have ok (g) (hg : g ∈ X.gs ++ X.gs') := odds_ok (h.grinds g hg).1
  rw [Rat.cast_list_sum, List.map_map, List.map_append, List.sum_append]
  refine treePlan_risk fun dg => risk_mapOut _ (hplay_risk (List.sum_nonneg fun x hx => by
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hx; exact pos g) pos (fun a st hs => ?_) h.follows.1 fit.1 h.counts.1
    (fun g hg => ok g (List.mem_append_left _ hg)) (by rwa [Function.update_eq_self]))
  rw [← add_zero (List.sum _)]
  exact hplay_risk (st := st.say _) (cont := fun _ _ => .done (some [])) le_rfl pos (fun _ _ _ => ⟨rfl, le_rfl⟩) (h.follows.2 a) fit.2 h.counts.2.1
    (fun g hg => ok g (List.mem_append_right _ hg)) (by rwa [Lives, andThen_done, List.append_nil])
theorem rises (keys) (h0 : st.link.past = none) (hl : st.link.msg.length ≤ 2 ^ 17) :
    Rises (crank X.p keys) (X.prover st) (2 + base 0 X.i) (treesFrom X.p X.i + ((X.gs ++ X.gs').map triesOf).sum) := by
  have fit := allFit_append.1 h.fit
  have := F.small
  rw [← h.first.2, List.map_append, List.sum_append]
  refine tree_rises h.small rfl h.first.1 _ fun dg => ((hplay_rises (L := 2 ^ 17 + 12) (ss' := X.ss') h.small (by norm_num)
    (by norm_num [Nw]) (fun a st r c o hK hc hr hn hm => ?_) h.follows.1 fit.1 h.single.1 h.keeps h.first.1
    (by rw [say_num, Link.next, h0]; rfl) (by simpa using h.counts.2.2) (fun g hg => (h.grinds g (List.mem_append_left _ hg)).2)
    (by simp [Link.say]; omega) (.inl h.single.2.2.1)).mono (by rw [h.first.2]; unfold base; omega) le_rfl).mapOut _
  have := h.short a
  exact hplay_rises (st := st.say _) (cont := fun _ _ => .done (some [])) (L := 2 ^ 17 + 12 + 8192) (ss' := []) (n := 0) h.small (by norm_num) (by norm_num [Nw])
    (fun _ _ _ _ _ _ _ _ _ _ => trivial) (h.follows.2 a) fit.2 h.single.2.1 (by rwa [andThen_done]) hc
    ((congrArg _ (say_num _ _)).trans hr) hn (fun g hg => (h.grinds g (List.mem_append_right _ hg)).2)
    (by simp [Hst.say, Link.say]; omega) (.inl h.single.2.2.2)
theorem parses {D : Log} {π} (hI : Held D X.p st X.i) (hw : ∀ x, (st.rows X.i x).length = X.p.width X.i)
    (hr : ∀ w, ∀ j < X.i, X.roots w j = st.roots j) (hπ : (X.prover st).Reaches D π) : Parses D X.check st.link π := by
  obtain ⟨dg, full, h1⟩ := treePlan_reaches hπ
  obtain ⟨π', h2, rfl⟩ := reaches_mapOut h1
  refine parses_recv (by simp; omega) (hplay_parses (st := ⟨_, _, _, _⟩) (fun a st π r c o hI hK hπ => parses_absorb ?_) h.follows.1 h.keeps
    (hI.commit _ full hw (hr _) ((h.root _).trans (funext fun j => ?_))) h2)
  · refine hplay_parses (st := st.say _) (fun _ _ _ _ _ _ _ _ e t _ ht => ⟨(), t, yields_need.2 ⟨?_, rfl⟩⟩) (h.follows.2 a)
      (by rwa [andThen_done]) hI hπ
    exact ht.trans (Option.some.inj e).symm
  · rw [List.getD_append_right _ _ _ _ (by simp), List.getD_eq_getElem _ _ (by simp)]
    simp
end Parts

/-! ## The key -/

theorem via_ends {C C' V α : Type} (φ : C → C') {R : C' → Option V} {a : α} : ∀ {p : Prog C (fun _ => V) α},
    Ends (R ∘ φ) p a → Ends R (p.via fun c => Common.call (R := fun _ => V) (φ c)) a
  | .ret _, h => h
  | .draw _ _, ⟨x, h⟩ => ⟨x, via_ends φ h⟩
  | .ask _ _, ⟨v, hv, h⟩ => ⟨v, hv, via_ends φ h⟩
theorem Parses.ends {D : Log} {a : Act A} {l π} (h : Parses D a l π) :
    Ends D ((· ≠ none) <$> a ⟨l, π, fun _ _ => none, fun _ => none⟩) True :=
  let ⟨_, _, y⟩ := h _ rfl rfl; ends_bind'.2 ⟨_, y, by simp [Ends, pure]⟩

/-- **Completeness of a keyed check** whose rest is a check in two parts on the known words. -/
theorem completes_keyed {Stmt : Type} [Fintype (Cell Srt)] (Y : Outer.Check Srt Stmt) (e : Y.Pf = List Word) (x : Stmt)
    {X : Parts A} (h : X.Ok) (h0 : X.i = 0) (rows) (cls : Cls) (known : Val → List Word) (hk : ∀ u, (known u).length ≤ 2 ^ 17)
    (hw : ∀ r, (rows 0 r).length = X.p.width 0) (hn : ∀ π u, Y.name x π u = .round cls 0 0 (cut (known u)))
    (hr : ∀ π u, Y.rest x π u = (· ≠ none) <$> X.check ⟨⟨cls, none, 0, known u⟩, cast e π, fun _ _ => none, fun _ => none⟩)
    (hs : SurvQ X.p (fun _ => True) (andThen X.q X.k) rows ((X.gs ++ X.gs').map oddsQ)) :
    Completes (Y.keyed cv).system x (treesFrom X.p 0 + ((X.gs ++ X.gs').map triesOf).sum + 2)
      (((X.gs ++ X.gs').map miss).sum : ℚ) := by
  let st (u : Val) : Hst := ⟨⟨cls, none, 0, known u⟩, rows, 0, 0⟩
  let rank : Option (Fin 8 → Word) × Cell Srt → ℕ := fun
    | (none, .keys _) => 0
    | (none, _) => 1
    | (some _, c) => crank X.p (fun _ => 0) c
  let P : HPlan (Option (Fin 8 → Word) × Cell Srt) Val Y.Pf := .ask (none, .keys (Y.list x)) fun u =>
    .ask (none, .round cls 0 0 (cut (known u))) fun w => ((X.prover (st u)).mapCell (keyCell (cv w))).mapOut (cast e.symm)
  have rise : Rises rank P 0 (treesFrom X.p 0 + ((X.gs ++ X.gs').map triesOf).sum + 2) :=
    ⟨le_rfl, by omega, fun u => ⟨le_rfl, by omega, fun w => (Rises.mapCell _ (by
      rw [show rank ∘ keyCell (cv w) = crank X.p fun _ => 0 from funext fun c => by cases c <;> rfl]
      exact (h0 ▸ Parts.rises h (st := st u) _ rfl (hk u)).mono (by simp [rank, base]) le_rfl)).mapOut _⟩⟩
  haveI : Nonempty (Y.keyed cv).system.Pf := ⟨cast e.symm []⟩
  refine completes_of_plan (Y.keyed cv).system x P _ _ (rise.fresh fun _ h => h.elim)
    (fun u w => risk_mapOut _ (risk_mapCell _ (Parts.risk h (st := st u) hs))) rise.cost
    (fun π u w => noDraw_via (h := fun c => Common.call _) (fun _ _ => (trivial : True))
      (hr π u ▸ noDraw_map _ (Parts.dry _))) fun D π ⟨u, h1, w, h2, h3⟩ => ⟨u, h1, w, (hn π u).symm ▸ h2, via_ends _ ?_⟩
  obtain ⟨π', h4, rfl⟩ := reaches_mapOut h3
  rw [hr, cast_cast, cast_eq]
  exact (Parts.parses h (st := st u) (fun _ hi => by omega) (h0 ▸ hw) (fun _ _ hi => by omega) (reaches_mapCell h4)).ends

end Aggregate.Flat3
