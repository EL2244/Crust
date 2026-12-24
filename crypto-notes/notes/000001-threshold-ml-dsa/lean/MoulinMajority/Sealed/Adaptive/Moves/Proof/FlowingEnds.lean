import MoulinMajority.Sealed.Adaptive.Moves.Proof.FlowingRules
/-! # At a fixed table, the program on the reads gives the hosts before and after the step -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Flow
open Common hiding put put_self put_ne
open Classical Function Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority.Adaptive.Sessions (pairOf)
open MoulinMajority.Adaptive.Sealed.Many (runOut runOut_ask low lowLaw)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
variable {G : Setup} {α β : Type}
attribute [local irreducible] pairOf
variable {W : Gear G} {g : Tbl G} {s : Mid G} {S : Shown G} {K : Keyring G} {l : Names G} {r : List (Dig × Dig)}

theorem noDraw_tr (z : At G) : NoDraw (tr l z) := by unfold tr; split <;> exact fun _ => trivial
theorem noDraw_skeleton (x : Svc G) : NoDraw (skeleton W x s) := by
  have one (x l) : NoDraw ((mid W true true false x s).via (tr l)) := noDraw_via (noDraw_mid ..) noDraw_tr
  unfold skeleton; split
  · exact noDraw_ite trivial (Hop.noDraw_bind (noDraw_mapM (fun _ => by exact fun _ _ _ => trivial) _) fun _ =>
      Hop.noDraw_bind (noDraw_mapM (fun _ => by exact fun _ _ _ => trivial) _) fun _ =>
      Hop.noDraw_bind (noDraw_via (noDraw_mapM (fun _ => Hop.noDraw_map _ (noDraw_value _)) _) noDraw_tr) fun _ =>
      Hop.noDraw_bind (noDraw_via (noDraw_mapM (fun _ => by exact fun _ _ => trivial) _) noDraw_tr) fun _ =>
      Hop.noDraw_bind (noDraw_via (noDraw_mapM noDraw_value _) noDraw_tr) fun _ => trivial)
  · exact noDraw_ite (fun _ => trivial) (one ..)
  · exact noDraw_ite trivial fun _ => trivial
  all_goals exact one ..
theorem noDraw_before (a : Read G) : NoDraw (before a) := by
  rcases a with _ | _ | _ | _ | _ | _ | _ | _ | _ | (_ | _) <;> first | exact fun _ => trivial | exact fun _ _ => trivial | exact fun _ _ _ => trivial
theorem noDraw_after (a : Read G) : NoDraw (after false true true a) := by
  rcases a with _ | _ | ⟨_, _, _, _, _ | _⟩ | _ | ⟨_, _, _, _, _, _ | _⟩ | _ | _ | _ | _ | (_ | _) <;>
    first | exact fun _ => trivial | exact fun _ _ => trivial | exact fun _ _ _ => trivial
theorem Tidy.eval {g' : Tbl G} {P : α → Prop} {p : Low G α} (h : Tidy (fun z => g z = g' z) P p) : eval g p = eval g' p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact ih _ (h _)
  | ask z k ih => rw [eval_ask, eval_ask, ← h.1]; exact ih _ (h.2 _)
theorem eval_keys (j) : eval g (keysOf s j) =
    (s.named.filter fun z => z.hidden ∧ (s.toChest.mate j (pairOf z.i z.j)).isSome).map fun z => ((pairOf z.i z.j, z.h), g.value z) := by
  simp only [keysOf, eval_mapM, eval_map, eval_value]
theorem eval_draws (j) : eval g (drawsOf s j) = (s.vault.sources.filter (·.1 = j)).map fun x => ⟨j, x.2, g.cell (.drawn j x.2), g.cell (.secret j x.2)⟩ :=
  eval_mapM ..
theorem eval_known : eval g (knownOf s) = (s.named.filter (¬ ·.hidden)).map g.value := by simp only [knownOf, eval_mapM, eval_value]
theorem wish_eq {hid i x} (n : ¬ Refused s.vault i x) :
    eval g (mid W true hid false (.wish i x) s) = @does G W g true hid false i (Bad.of s.vault.fallen.toFinset) x s := by rw [mid, if_neg n]; rfl

section
variable [Bad] {hid : Bool} {i j : Party G} {h : Option (Handle G)} {rid : Dig} {out : Bool} {R : Finset (Party G)}
theorem flow_crossed (c : s.Barred rid R) : does W g true hid false i (.flow j h rid out R) s = (0, { s with toChest := s.toChest.enter W i j h }) :=
  (does_flow ..).trans (if_pos ⟨rfl, c⟩)
theorem flow_veiled (c : ¬ s.Barred rid R) (u : j ∉ G.corrupt ∨ (s.entered W i j h rid R).toChest.Noted i j h rid) :
    does W g true true false i (.flow j h rid out R) s = let x := if out then (i, j) else (j, i); let y := (s.entered W i j h rid R).toChest.judge i j h rid
      (if y.1 then g.extra (.flow rid x.1 x.2) else g.extra (.flow rid x.1 x.2) + g.extra (.off h rid x.1 x.2), { s.entered W i j h rid R with toChest := y.2 }) :=
  (does_flow ..).trans ((if_neg fun w => c w.2).trans (if_pos ⟨rfl, u⟩))
theorem flow_open (c : ¬ s.Barred rid R) (u : ¬ (hid ∧ (j ∉ G.corrupt ∨ (s.entered W i j h rid R).toChest.Noted i j h rid))) :
    does W g true hid false i (.flow j h rid out R) s = let x := if out then (i, j) else (j, i); let s' := s.entered W i j h rid R; let y := s'.runAt W g hid i j h rid R
      (update (s'.askAt W g hid false (.streams y (nums h R x.1 x.2))) .online (s'.padAt W g i j h rid x R), { s' with rks := (rid, y) :: s'.rks }) :=
  (does_flow ..).trans ((if_neg fun w => c w.2).trans (if_neg u))
end

/-! ## After the step -/
theorem tr_after (l : Names G) : (fun z => eval (fun a => eval g (after false true true a)) (tr l z)) = g := funext fun z => by unfold tr; split <;> rfl
theorem after_eq (x : Svc G) : eval (fun a => eval g (after false true true a)) (skeleton W x s) = eval g (mid W true true false x s) := by
  have one {β} (p : Low G β) (l) : eval (fun a => eval g (after false true true a)) (p.via (tr l)) = eval g p := by rw [eval_via, tr_after]
  unfold skeleton; split
  · next j =>
    rw [eval_fall]; split
    · rfl
    simp only [eval_bind, eval_mapM, one, eval_keys, eval_draws, eval_known, eval_pure, felled, Mid.fellAt, Chest.fellAt, List.map_map]
    rw [List.map_congr_left (f := Prod.snd ∘ _) (g := g.flows s.toChest.role j fun rid k => (g.extra (.flow rid j k), g.extra (.flow rid k j))) fun ⟨_, _, _, b⟩ _ => by
      cases b; exacts [rfl, by simp only [Tbl.flows, if_true, Prod.fst_zero, Prod.snd_zero, add_zero]; rfl],
      List.map_congr_left (f := Prod.fst ∘ _) (g := fun x => (x.1, g.extra (.run x.2.2.1 x.1 (pairOf j x.2.1) (rising x.2.2.1 (s.toChest.role x.1) (pairOf j x.2.1))))) fun _ _ => rfl]
    rfl
  · next i j h rid out R =>
    split
    · next c =>
      rw [wish_eq (by simpa [Refused] using c.1), @flow_veiled G W g s (Bad.of _) i j h rid out R c.2.1 (c.2.2.imp_left (mt mem_bad.1)), eval_map]
      dsimp only
      cases ((s.entered W i j h rid R).toChest.judge i j h rid).1 <;> rfl
    · exact one ..
  · next i u th =>
    by_cases n : Refused s.vault i (.wide u th)
    · rw [if_pos (.inl n), mid, if_pos n]; rfl
    rw [wish_eq n, does_wide]
    by_cases c : s.Crossed th true
    · rw [if_pos (.inr c), if_pos ⟨rfl, c⟩]; rfl
    · rw [if_neg (not_or.2 ⟨n, c⟩), if_neg fun w => c w.2]; rfl
  all_goals exact one ..

/-! ## Before the step -/
/-- The state with no names in key runs and no streams that were set. -/
def bare (s : Mid G) (r : List (Dig × Dig)) : Mid G := { s with truth := [], offs := [], flows := [], lates := [], wides := [], rks := r }
/-- The table in which the cell of an identifier holds the run key under the first name. -/
def renamed (l : Names G) (g : Tbl G) : Tbl G := fun z => eval (fun a => eval g (before a)) (tr l z)
/-- The values that were set are those of the oracles. -/
def Fills (g : Tbl G) (s : Mid G) : Prop := (∀ z ∈ s.flows, z.2 = g (baseAt z.1.1 (.inl z.1.2))) ∧ (∀ z ∈ s.lates, z.2 = g (padAt z.1.1 z.1.2.1 z.1.2.2.1.1 z.1.2.2.1.2 z.1.2.2.2)) ∧
  ∀ z ∈ s.wides, z.2.1 = g (baseAt z.1 (.inr ())) ∧ z.2.2 = g (widerAt z.2.1)
theorem plain_eval {P : α → Prop} {p : Low G α} (h : Tidy Plain P p) : eval (renamed l g) p = eval g p :=
  Tidy.eval (h.mono (fun z u => by rw [renamed, tr_plain u]; rfl) fun _ => id)
theorem ownAt_eq (o p) (u : Keying G) : eval g ((bare s r).toChest.ownAt look peek false o p u) = eval (renamed s.names g) (s.toChest.ownAt look peek true o p u) := by
  cases u
  · simp only [Chest.ownAt, Bool.false_eq_true, false_and, if_false, true_and]; split
    · next e => exact (show eval (fun a => eval g (before a)) (tr s.names (.inl (.inl (.key ..)))) = _ by rw [tr, e.1, e.2]; rfl).symm
    · rfl
  all_goals rfl
theorem own_eq (o R) (u : Keyed G) : eval g ((bare s r).toChest.own look peek false o R u) = eval (renamed s.names g) (s.toChest.own look peek true o R u) := by
  cases u
  exacts [ownAt_eq (r := r) o _ (.run ..), rfl, rfl]
theorem vault_eq (k : Vault G) {g' : Tbl G} {rd rd' : (c : Cell G) → Low G c.Ans} {rest rest' : (x : Spot G) → Low G x.Ans}
    (h : ∀ c, (∀ rid p, c ≠ .key rid p) → eval g (rd c) = eval g' (rd' c)) (x) (h' : eval g (rest x) = eval g' (rest' x)) : eval g (k.ask rd rest x) = eval g' (k.ask rd' rest' x) := by
  cases x with
  | draw => simp only [Vault.ask]; cases k.fallen.find? _; exacts [h', h (.drawn ..) nofun]
  | nonce => simp only [Vault.ask]; cases k.draws.find? _; exacts [h', by dsimp only [Option.elim]; split_ifs; exacts [h (.nonce ..) nofun, h (.beside _ _ (.nonce ..)) nofun]]
  | secret => simp only [Vault.ask]; cases k.draws.find? _; exacts [h', by dsimp only [Option.elim]; split_ifs; exacts [h (.secret ..) nofun, h (.beside _ _ (.secret ..)) nofun]]
  | seeds => simp only [Vault.ask]; cases k.draws.find? _; exacts [h', by dsimp only [Option.elim]; split_ifs; exacts [h (.seeds ..) nofun, h (.beside _ _ (.seeds ..)) nofun]]
  | _ => exact h'
variable (F : Fills g s)
include F
theorem pub_eq (x) : eval g (pub (bare s r) false x) = eval (renamed s.names g) (pub s true x) := by
  unfold pub Chest.ask
  refine vault_eq (g := g) (g' := renamed s.names g) s.vault (fun c n => ?_) x ?_
  · cases c with
    | key rid p => exact (n _ _ rfl).elim
    | base x => cases x <;> rfl
    | _ => rfl
  cases x with
  | keyed y u =>
    show Hop.eval g ((s.toChest.route y).elim _ _) = Hop.eval _ ((s.toChest.route y).elim _ _)
    cases s.toChest.route y; exacts [rfl, ownAt_eq (r := r) ..]
  | streams y n =>
    show _ = Hop.eval _ ((s.flows.lookup (y, n)).elim _ _)
    cases e : s.flows.lookup (y, n)
    exacts [rfl, (F.1 _ (lookup_mem e)).symm]
  | _ => rfl
theorem pad_eq (o rid x n) : eval g ((bare s r).toChest.late peek o rid x n) = eval (renamed s.names g) (s.toChest.late peek o rid x n) := by
  simp only [Chest.late]
  cases e : s.lates.lookup (o, rid, x, n)
  exacts [rfl, (F.2.1 _ (lookup_mem e)).symm]
theorem more_eq (x) : eval g ((bare s r).toChest.more peek x) = eval (renamed s.names g) (s.toChest.more peek x) := by
  cases x with
  | context => rfl
  | half k y => exact (plain_eval (plain_read _)).symm
  | coins y t i j =>
    show eval g (s.toChest.more peek (.coins y t i j)) = _
    rw [Chest.more]; cases s.vault.draws.find? _; exacts [rfl, by dsimp only [Option.elim]; split <;> rfl]
  | pad y rid n =>
    show Hop.eval g ((s.toChest.route y).elim _ _) = Hop.eval _ ((s.toChest.route y).elim _ _)
    cases s.toChest.route y; exacts [rfl, pad_eq (r := r) F ..]
  | source y =>
    simp only [Chest.more]
    cases e : s.wides.lookup y
    exacts [rfl, (F.2.2 _ (lookup_mem e)).1.symm]
  | wide y =>
    simp only [Chest.more]
    cases e : s.wides.find? _ with
    | none => rfl
    | some z => have v := List.find?_some e; cases of_decide_eq_true v; exact (F.2.2 _ (List.mem_of_find?_eq_some e)).2.symm
omit F in
theorem enter_bare (i j o) : (bare s r).toChest.enter W i j o = (bare { s with toChest := s.toChest.enter W i j o } r).toChest := by
  cases o with
  | none => rfl
  | some h =>
    by_cases c : ∃ z ∈ s.named, (z.i, z.j, z.h) = (i, j, h)
    · rw [Chest.enter_known W s.toChest c, Chest.enter_known W (bare s r).toChest c]
    · rw [Chest.enter, Chest.enter, if_neg c]; exact if_neg c
omit F in
theorem found_bare (i j o) : (bare s r).toChest.found W i j o = s.toChest.found W i j o := by rw [Chest.found, enter_bare]; rfl
theorem using_eq (i j o R) (u : Keyed G) : (bare s r).usingAt W g false i j o R u = s.usingAt W (renamed s.names g) true i j o R u := by
  rw [Mid.usingAt, Mid.usingAt, Mid.using, Mid.using, Chest.under_eq, Chest.under_eq, found_bare]
  cases s.toChest.found W i j o
  · exact own_eq ..
  dsimp only [Option.elim]; split
  · exact own_eq ..
  · rw [eval_bind, eval_bind, plain_eval (tidy_value _)]; cases u <;> exact pub_eq F (.keyed ..)
theorem padded_eq (i j o rid x R) : (bare s r).padAt W g i j o rid x R = s.padAt W (renamed s.names g) i j o rid x R := by
  rw [Mid.padAt, Mid.padAt, Chest.padded_eq, Chest.padded_eq, found_bare]
  cases s.toChest.found W i j o
  · exact pad_eq (r := r) F ..
  dsimp only [Option.elim]; split
  · exact pad_eq (r := r) F ..
  · rw [eval_bind, eval_bind, plain_eval (tidy_value _)]; exact more_eq F (.pad ..)
theorem mark_eq (i κ l j out v) : (bare s r).markAt W g i κ l j out v = s.markAt W (renamed s.names g) i κ l j out v := using_eq F i j _ _ (.mark ..)
theorem echo_eq (i κ j out v e) : (bare s r).echoAt W g i κ j out v e = s.echoAt W (renamed s.names g) i κ j out v e := using_eq F i j _ _ (.echo ..)
theorem ask_eq [Bad] (x) : (bare s r).askAt W g false false x = s.askAt W (renamed s.names g) true false x := by
  rw [Mid.askAt, Mid.askAt, answer_eq, answer_eq]; exact pub_eq F x
omit F in
/-- The answers are equal, and the first state is the second with less in it. -/
def Like (y y' : β × Mid G) : Prop := ∃ r, y = (y'.1, bare y'.2 r)
theorem does_like [Bad] (i) (x : Wish G) (c : Calm (.wish i x) ∨ ∃ κ u th, x = .old κ (.seeds u th)) :
    Like (does W g true false false i x (bare s r)) (does W (renamed s.names g) true true false i x s) := by
  refine ⟨r, ?_⟩
  rcases x with ⟨κ, x⟩ | _ | ⟨u, t, j⟩ | _ | _ | _
  · cases x with
    | ora | hash | nonce => rfl
    | pub => rw [does_pub, does_pub, ask_eq F]
    | seeds u th =>
      rw [does_seeds, does_seeds]
      by_cases a : true ∧ s.Crossed th false
      exacts [by rw [if_pos a]; exact if_pos a, by rw [if_neg a]; exact if_neg a]
    | runKey => exact (c.elim id nofun).elim
    | tag => rw [does_tag, does_tag, echo_eq F]; rfl
    | check => rw [does_check, does_check, echo_eq F]; rfl
    | due => simp only [does_due, mark_eq F]; rfl
    | expects => rw [does_expects, does_expects, mark_eq F]; rfl
    | close l v S last m =>
      rw [does_close, does_close]
      by_cases a : true ∧ ¬ s.Agrees l v S i κ
      · rw [if_pos a]; exact if_pos a
      rw [if_neg a]
      refine (if_neg a).trans ?_
      have e : (bare s r).closed W g false i κ l v S m = bare (s.closed W (renamed s.names g) false i κ l v S m) r := by
        by_cases u : s.Gave l v i
        · rw [Mid.closed, Mid.closed, if_pos u]; exact if_pos u
        · rw [Mid.closed, Mid.closed, if_neg u]; refine (if_neg u).trans ?_; simp only [Bool.false_eq_true, false_and, if_false]; rfl
      have n : (s.closed W (renamed s.names g) false i κ l v S m).names = s.names ∧ Fills g (s.closed W (renamed s.names g) false i κ l v S m) := by
        unfold Mid.closed; split <;> exact ⟨rfl, F⟩
      have hm := funext fun l => funext fun j => funext fun out => funext (mark_eq (W := W) (r := r) n.2 i κ l j out)
      rw [e, Mid.sealedAt, Mid.sealedAt, show Mid.markAt W g i κ (bare _ r) = _ from hm, n.1]
      simp only [Bool.false_eq_true, false_and, if_false]; rfl
  · rfl
  · rw [does_send, does_send]
    show (s.sends.lookup _).elim _ _ = _
    cases s.sends.lookup (i, u, t, j)
    swap; · rfl
    simp only [Option.elim, Chest.posted]
    by_cases a : j ∈ s.vault.fallen
    exacts [by rw [if_pos a, if_pos (show j ∈ (bare s r).vault.fallen from a)]; rfl, by rw [if_neg a, if_neg (show j ∉ (bare s r).vault.fallen from a)]; rfl]
  exacts [(c.elim id nofun).elim, (c.elim id nofun).elim, rfl]
omit F in
theorem veiled_found (k : Good (part s) S K) {i j h rid R} (c : Veiled W s i j h rid R) : ∀ z ∈ (s.entered W i j h rid R).toChest.found W i j h, z.hidden := fun z e => by
  obtain ⟨h, rfl, e⟩ := Option.bind_eq_some_iff.1 e
  have n : ((s.entered W i j (some h) rid R).toChest.enter W i j (some h)) = (s.entered W i j (some h) rid R).toChest := Chest.enter_known W _ (s.toChest.enter_has W i j h)
  rw [n] at e
  have v := List.find?_some e
  obtain ⟨rfl, rfl, rfl⟩ : z.i = i ∧ z.j = j ∧ z.h = h := by simpa using v
  obtain ⟨nm, e', hn⟩ := part_enter W s z.i z.j (some z.h)
  have := (show Good (part { s with toChest := s.toChest.enter W z.i z.j (some z.h) }) S K from e' ▸ k.enter hn).named z (List.mem_of_find?_eq_some e)
  rw [show (part { s with toChest := _ }).fallen = s.vault.fallen from congrArg Part.fallen e'] at this
  exact c.2.2.elim (fun n => this.resolve_right (·.elim c.1 n)) fun n => by
    obtain ⟨z', m, u⟩ := n.2 _ rfl
    cases e.symm.trans m; exact u
omit F in
theorem veiled_run (k : Good (part s) S K) {i j h rid R} (c : Veiled W s i j h rid R) (x) :
    (bare (s.entered W i j h rid R) r).runAt W g false i j h rid R = g.extra (.run h rid (pairOf i j) (rising h R (pairOf i j))) ∧
      (bare (s.entered W i j h rid R) r).padAt W g i j h rid x R = g (padAt h rid x.1 x.2 (marks h R x.1 x.2)) := by
  have own : eval g ((bare (s.entered W i j h rid R) r).toChest.own look peek false h R (.run rid (pairOf i j))) = g.extra (.run h rid (pairOf i j) (rising h R (pairOf i j))) := by
    simp only [Chest.own, Bool.false_eq_true, false_and, if_false]; rfl
  rw [Mid.runAt, Mid.usingAt, Mid.using, Chest.under_eq, Mid.padAt, Chest.padded_eq, found_bare]
  have := veiled_found k c
  cases e : (s.entered W i j h rid R).toChest.found W i j h with
  | none => exact ⟨own, rfl⟩
  | some z => rw [Option.elim, Option.elim, if_pos (this z e), if_pos (this z e)]; exact ⟨own, rfl⟩
theorem before_like (k : Good (part s) S K) (x : Svc G) : let y := eval (fun a => eval g (before a)) (skeleton W x s)
    Like (eval g (mid W true false false x (bare s r))) y ∧ Fills g y.2 := by
  let _ := Bad.of s.vault.fallen.toFinset
  have one {β} (p : Low G β) (l) : eval (fun a => eval g (before a)) (p.via (tr l)) = eval (renamed l g) p := eval_via ..
  have wish (i x l) (u : ¬ Refused s.vault i x → Like (does W g true false false i x (bare s r)) (does W (renamed l g) true true false i x s)) :
      let y := eval (fun a => eval g (before a)) ((mid W true true false (.wish i x) s).via (tr l))
      Like (eval g (mid W true false false (.wish i x) (bare s r))) y ∧ Fills g y.2 := by
    rw [one]
    by_cases n : Refused s.vault i x
    · rw [mid, mid, if_pos n, if_pos (show Refused (bare s r).vault i x from n)]; exact ⟨⟨r, rfl⟩, F⟩
    · obtain ⟨-, -, -, -, -, a, b, c, -⟩ := does_vault W (renamed l g) true true false i s x
      rw [wish_eq n, wish_eq (s := bare s r) n]; exact ⟨u n, by rw [Fills, a, b, c]; exact F⟩
  rcases x with z | x | x | z | _ | j | ⟨i, x⟩
  · exact ⟨⟨r, rfl⟩, F⟩
  · rw [skeleton_calm (x := .ask x) trivial, one, mid, mid, eval_map, eval_map]; exact ⟨⟨r, congrArg (·, _) (ask_eq F x)⟩, F⟩
  · rw [skeleton_calm (x := .more x) trivial, one, mid, mid, eval_map, eval_map]; exact ⟨⟨r, congrArg (·, _) (more_eq F x)⟩, F⟩
  · exact ⟨⟨r, rfl⟩, F⟩
  · exact ⟨⟨r, rfl⟩, F⟩
  · rw [eval_fall, skeleton]
    by_cases c : j ∈ s.vault.fallen
    · rw [if_pos c, if_pos (show j ∈ (bare s r).vault.fallen from c)]; exact ⟨⟨r, rfl⟩, F⟩
    rw [if_neg c, if_neg (show j ∉ (bare s r).vault.fallen from c)]
    simp only [eval_bind, eval_mapM, one, plain_eval (tidy_keys j), plain_eval (tidy_draws j), plain_eval tidy_known, eval_keys, eval_draws, eval_known, eval_pure]
    have laid (z : Laid G) (m : z ∈ (((s.toChest.flowing j).map fun x => Hop.eval (fun a => Hop.eval g (before a)) (freed s.toChest.role j x)).map (·.2)).flatten) :
        z.1.2 = g (baseAt z.1.1.1 (.inl z.1.1.2)) ∧ z.2.2 = g (padAt z.2.1.1 z.2.1.2.1 z.2.1.2.2.1.1 z.2.1.2.2.1.2 z.2.1.2.2.2) := by
      obtain ⟨_, m₁, u⟩ := List.mem_flatten.1 m
      obtain ⟨_, m₂, rfl⟩ := List.mem_map.1 m₁
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 m₂
      have back (f : PairStreams) (p : Pad) : update (crossed f p).1 .online (crossed f p).2 = f := by simp [crossed]
      rcases List.mem_cons.1 u with rfl | u
      · exact ⟨back .., rfl⟩
      · cases List.mem_singleton.1 u
        refine ⟨(back ..).trans ?_, rfl⟩
        show g.cell (.base (.streams (g.extra (.run _ _ (pairOf x.2.1 j) (rising _ _ (pairOf x.2.1 j)))) _)) = _
        rw [pair_swap]; rfl
    refine ⟨⟨r, rfl⟩, fun z m => (List.mem_append.1 m).elim (F.1 z) fun m => ?_, fun z m => (List.mem_append.1 m).elim (F.2.1 z) fun m => ?_,
      fun z m => (List.mem_append.1 m).elim (F.2.2 z) fun m => ?_⟩
    · obtain ⟨y, c, rfl⟩ := List.mem_map.1 m; exact (laid y c).1
    · obtain ⟨y, c, rfl⟩ := List.mem_map.1 m; exact (laid y c).2
    · obtain ⟨x, -, rfl⟩ := List.mem_map.1 m; exact ⟨rfl, rfl⟩
  by_cases c : Calm (.wish i x)
  · rw [skeleton_calm c]; exact wish i x _ fun _ => does_like F i x (.inl c)
  rcases x with ⟨κ, x⟩ | _ | _ | ⟨j, h, rid, out, R⟩ | ⟨u, th⟩ | _
  all_goals first | exact (c trivial).elim | skip
  · cases x with
    | seeds u th => exact wish i _ _ fun _ => does_like F i _ (.inr ⟨_, _, _, rfl⟩)
    | runKey j rid =>
      refine wish i _ _ fun _ => ?_
      rw [does_runKey, does_runKey]
      by_cases a : true ∧ (s.Crossed rid false ∨ κ.new ≠ ∅)
      · rw [if_pos a]; exact ⟨r, if_pos a⟩
      have e : (bare s r).listed i κ j rid = bare (s.listed i κ j rid) r ∧ Fills g (s.listed i κ j rid) := by unfold Mid.listed; split <;> exact ⟨rfl, F⟩
      rw [if_neg a, if_neg (show ¬ (true ∧ ((bare s r).Crossed rid false ∨ κ.new ≠ ∅)) from a), e.1, Mid.runAt, using_eq e.2]; exact ⟨_, rfl⟩
    | _ => exact (c trivial).elim
  · have e : (bare s r).entered W i j h rid R = bare (s.entered W i j h rid R) r := by rw [Mid.entered, enter_bare]; rfl
    obtain ⟨a, b, e'⟩ := s.toChest.enter_eq W i j h
    have F' : Fills g (s.entered W i j h rid R) ∧ (s.entered W i j h rid R).names = s.names := by rw [Mid.entered, e']; exact ⟨F, rfl⟩
    rw [skeleton]; split
    · next v =>
      obtain ⟨c, d, e'⟩ := (s.entered W i j h rid R).toChest.judge_eq i j h rid
      rw [show Hop.eval g _ = does W g true false false i _ (bare s r) from wish_eq (s := bare s r) fun w => w.elim v.1 id,
        flow_open (hid := false) (s := bare s r) v.2.1 fun w => (nomatch w.1), e, eval_map, e']
      dsimp only
      rw [(veiled_run k v (i, j)).1, (veiled_run k v _).2, ← pair_out i j out, Mid.askAt, answer_eq]
      exact ⟨⟨_, rfl⟩, F'.1⟩
    next v =>
    refine wish i _ _ fun n => ?_
    by_cases a : s.Barred rid R
    · rw [flow_crossed a, flow_crossed (s := bare s r) a, enter_bare]; exact ⟨r, rfl⟩
    rw [flow_open (hid := false) (s := bare s r) a fun w => (nomatch w.1), flow_open a fun w => v ⟨fun u => n (.inl u), a, w.2.imp_left (mt mem_bad.2)⟩, e]
    dsimp only
    rw [Mid.runAt, using_eq F'.1, ask_eq F'.1, padded_eq F'.1, F'.2]
    exact ⟨_, rfl⟩
  · rw [skeleton]
    by_cases n : Refused s.vault i (.wide u th)
    · rw [if_pos (.inl n), mid, if_pos (show Refused (bare s r).vault i _ from n)]; exact ⟨⟨r, rfl⟩, F⟩
    rw [wish_eq (s := bare s r) n, does_wide]
    by_cases c : s.Crossed th true
    · rw [if_pos (.inr c)]; exact ⟨⟨r, if_pos ⟨rfl, c⟩⟩, F⟩
    · rw [if_neg (not_or.2 ⟨n, c⟩)]; exact ⟨⟨r, if_neg fun w => c w.2⟩, F⟩
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Flow
