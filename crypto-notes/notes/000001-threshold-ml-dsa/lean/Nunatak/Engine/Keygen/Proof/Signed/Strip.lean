import Nunatak.Engine.Keygen.Proof.Signed.Inv
import Nunatak.Engine.Keygen.Proof.Bind.Lock
/-! # Without a forged message, the game runs in step with the game below -/
noncomputable section
namespace Nunatak.Engine.Keygen.Signed
open Classical Function Common Nunatak.Protocol Nunatak.Whole Sound
open Bind (Sent helloOf OProg act got draws started blank digestOf noteAfter Checks Gives Acts Tidy Draws third_facts Lock hostOn)
variable {G : FieldQ} {κ : Kem} {Γ : Scheme} {Yb Y α β σ : Type} {L : ℕ}
variable (c : Party) (code : Party → Said κ → Bytes)

/-- The run as the game below holds it. -/
def low (r : Run G κ Γ Y) : Bind.Run G κ Y := ⟨r.run, level r.note.toNote⟩
/-- What the reduction keeps of it. -/
def keptOf (r : Run G κ Γ Y) : Kept κ := ⟨r.note.roles, r.note.own, r.note.digest, said c r.base⟩
theorem level_after (i : Party) (bad : Option (Msg G κ)) (peer) {src src' : Option ℕ} (o) (round : ℕ) {ok ok' : Prop} (n : Bind.Note κ)
    (g : Option Str64) (h : round = 2 → (ok ↔ ok') ∧ src = src') :
    level (noteAfter c i bad peer src o round ok n g) = noteAfter c i bad peer src' o round ok' (level n) (g.map fun _ => 0) := by
  unfold noteAfter
  by_cases a : round = 1
  · simp only [if_pos a, level]
    congr 1
    funext j
    by_cases e : j = i
    · rw [e, update_self, update_self]
    · rw [update_of_ne e, update_of_ne e]
  by_cases b : round = 0
  · simp only [if_neg a, if_pos b]; rfl
  simp only [if_neg a, if_neg b]
  by_cases e : round = 2
  · rw [← (h e).2, ← propext (h e).1]
    split <;> rfl
  · rw [if_neg fun x => e x.1, if_neg fun x => e x.1]
theorem find_kept (s : List (Run G κ Γ Y)) (j : Party) (w : Said κ) :
    ((s.map (keptOf c)).findIdx? fun n => n.said j = some w) = source c s j w := by
  rw [List.findIdx?_map]; rfl

variable [Fintype Yb] [Nonempty Yb] (C : Wire.Code G L) (nm : Str64 → Bytes → Str64) (Mac : Str32 → Bytes → Wire.Tag)
  (F : Str32 → Name → (Yb × Wire.Link L) × KRec G) (expandA : Rho → Mat) (dg : Digest G κ Γ) (ks : Party → Γ.PK × Γ.SK)
/-- The reduction's layer over the honest parties of the game below. -/
def below (x : Call G κ ⊕ Ask G κ Γ Yb) (u : List (Kept κ) × Bind.Runs G κ Yb L) :
    OProg G κ (Two Call.Reply Ask.Reply x × List (Kept κ) × Bind.Runs G κ Yb L) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (layer c code dg ks x u.1).serve (hostOn c C nm Mac F expandA flat fun _ => draws) u.2
theorem oracle_serve (dg' : Bind.Digest G κ) (p : OProg G κ α) (b : Bind.Runs G κ Yb L) :
    (p.via fun y => call (R := Two Call.Reply Bind.Ask.Reply) (.inl y) : Bind.Adversary G κ Yb α).serve
      (hostOn c C nm Mac F expandA dg' fun _ => draws) b = (·, b) <$> p := by
  rw [serve_via]
  exact (serve_still call p b).trans (by rw [via_self])
variable {code}
theorem deliver_step (h : Plain Γ code) {s : Runs G κ Γ Yb L} (t : ∀ r ∈ s, Tidy r.base) (inv : Bind.Inv c (s.map Run.base))
    {k r i} (e : s[k]? = some r) (hi : i ≠ c) (live : ¬ (r.run.party i).done) (bad peer ik d msg xs)
    (n : ¬ (Ok c code (fun j => (ks j).1) r i d msg ∧ srcOf c s i msg (Ok c code (fun j => (ks j).1) r i d msg) = none)) :
    (fun y => (y.1, y.2.map (keptOf c), y.2.map low)) <$>
        keyed c code C nm Mac F expandA dg ks (.inr (.deliver k i bad peer ik d msg xs)) s =
      below c code C nm Mac F expandA dg ks (.inr (.deliver k i bad peer ik d msg xs)) (s.map (keptOf c), s.map low) := by
  have hr := List.mem_of_getElem? e
  have e₁ : (s.map (keptOf c))[k]? = some (keptOf c r) := by rw [List.getElem?_map, e]; rfl
  have e₂ : (s.map low)[k]? = some (low r) := by rw [List.getElem?_map, e]; rfl
  have no : ¬ (i = c ∨ (r.run.party i).done) := fun x => x.elim hi live
  obtain ⟨m₁, m₂, m₃⟩ := third_facts i c hi
  generalize hpk : (fun j => (ks j).1) = pk at n
  let src := srcOf c s i msg (Passes c code pk (r.note.digest i) i d msg)
  have two (x : (r.run.party i).stage = 2) : Ok c code pk r i d msg = Passes c code pk (r.note.digest i) i d msg := by
    simp only [Ok, x, true_and]
  have chk (x : (r.run.party i).stage = 2) : (Checks c (s.map low) (low r) i 0 src ↔ Ok c code pk r i d msg) ∧
      (Ok c code pk r i d msg → ((Bind.named (s.map low) src).bind fun u => u.run.sent 1 (third i c) i) =
        msg.map fun m => .cts m.1.2) := by
    by_cases ok : Ok c code pk r i d msg
    · obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 fun x => n ⟨ok, x⟩
      obtain ⟨m, rfl, own, -⟩ := id ok.2
      have ha' : src = some a := by rwa [two x] at ha
      rw [srcOf, if_pos ok] at ha
      obtain ⟨u, eu, su⟩ := source_some ha
      have nm : Bind.named (s.map low) src = some (low u) := by
        simp only [ha', Bind.named, Option.bind_some, List.getElem?_map, eu, Option.map_some]
      refine ⟨iff_of_true ⟨congrArg (Option.map _) own, ?_⟩ ok, fun _ => ?_⟩
      · rw [nm]; exact congrArg (Option.map _) (said_some su).1
      · have := (said_some su).2
        rw [m₃] at this
        rw [nm]; exact this
    · have : src = none := if_neg (two x ▸ ok)
      exact ⟨iff_of_false (by rw [this]; rintro ⟨-, ⟨⟩⟩) ok, fun a => absurd a ok⟩
  have mv : Bind.moves c C nm Mac F expandA (s.map low) (low r) i bad peer 0 src xs =
      moves c C nm Mac F expandA r i bad peer msg (Ok c code pk r i d msg) xs := by
    unfold Bind.moves moves
    congr 1
    show (if (r.run.party i).stage = 1 ∨ (r.run.party i).stage = 2 then _ else _) = _
    split
    swap
    · rfl
    next x =>
    congr 1
    show (if (r.run.party i).stage = 1 then _ else _) = given ..
    unfold given
    split
    · rfl
    next y =>
    have c2 := chk (x.resolve_left y)
    by_cases ok : Ok c code pk r i d msg
    · rw [if_pos (c2.1.2 ok), if_pos ok, c2.2 ok]
    · rw [if_neg fun z => ok (c2.1.1 z), if_neg ok]
  have lv (y : Option (Sent G κ) × Option (Outbox G κ × PState G κ)) (g : Option Str64) :
      low (nextRun c code pk s r i bad peer ik d msg y g) = ⟨r.run.after i (r.run.party i).stage y.2,
        noteAfter c i bad peer src y.1 (r.run.party i).stage (Checks c (s.map low) (low r) i 0 src) (low r).note (g.map fun _ => 0)⟩ := by
    refine congrArg (Bind.Run.mk _) (level_after c i bad peer y.1 _ _ g fun x => ⟨?_, by rw [two x]⟩)
    rw [checks_iff, (chk x).1]
    exact and_iff_left_of_imp fun ok z => n ⟨ok, z⟩
  have src_eq : (if Passes c code pk (r.note.digest i) i d msg then
      msg.bind fun m => (s.map (keptOf c)).findIdx? fun n' => n'.said (third i c) = some m.1 else none) = src := by
    simp only [find_kept]; rfl
  have no' : ¬ (i = c ∨ ((low r).run.party i).done) := no
  have dig : (keptOf c r).digest i = r.note.digest i := rfl
  simp only [keyed, hostBy, pre, e, if_neg no, hpk, below, layer, e₁, check_eq c pk h, shut_pure, pure_bind, dig, src_eq, serve_seq,
    askBind, serve_call, hostOn, e₂, if_neg no', mv, Bind.mark_eq, map_bind, bind_assoc, bind_map_left]
  refine bind_congr_leaves (moves_spec c C nm Mac F expandA r i bad peer msg _ xs) fun y hy => ?_
  have good := ((inv r.base (List.mem_map_of_mem hr)).2 i).1
  have same (g : Option Str64) (x : keptOf c (nextRun c code pk s r i bad peer ik d msg y g) = keptOf c r) :
      (s.set k (nextRun c code pk s r i bad peer ik d msg y g)).map (keptOf c) = s.map (keptOf c) := by
    obtain ⟨l, e'⟩ := List.getElem?_eq_some_iff.1 e₁
    rw [List.map_set, x, ← e', List.set_getElem_self]
  by_cases one : (r.run.party i).stage = 1
  · obtain ⟨dn, sn⟩ := said_early (c := c) (t r hr) live one.le
    have one' : ((low r).run.party i).stage = 1 := one
    have note (g : Option Str64) : (nextRun c code pk s r i bad peer ik d msg y g).note.toNote = { r.note.toNote with
        peer := update r.note.peer i peer, heard := update r.note.heard i (Bind.hears c i bad peer r.note.toNote),
        digest := update r.note.digest i g } := if_pos one
    have kept (g : Option Str64) : keptOf c (nextRun c code pk s r i bad peer ik d msg y g) = { keptOf c r with
        digest := update r.note.digest i g
        said := update (said c r.base) i (said c (nextRun c code pk s r i bad peer ik d msg y g).base i) } := by
      unfold keptOf
      rw [note]
      congr 1
      funext j
      by_cases x : j = i
      · rw [x, update_self]
      · rw [update_of_ne x, said_next (.inr x)]
    rcases hy.1 with rfl | ⟨z, out, st', rfl, f, kp⟩
    · have sd : said c (nextRun c code pk s r i bad peer ik d msg (none, none) none).base i = none := by
        rw [said, Run.base, note]; simp
      simp only [digestOf, Option.isSome_none, Bool.false_eq_true, and_false, if_false, pure_bind, signs, if_pos one, sd, Option.map_none,
        Option.elim, map_pure, serve_pure, List.map_set, lv]
      rw [← List.map_set, same none (by rw [kept, sd, ← sn, update_eq_self, ← dn, update_eq_self]; rfl)]
      rfl
    · have sd (g : Str64) : said c (nextRun c code pk s r i bad peer ik d msg (some z, some (out, st')) (some g)).base i =
          (ctsOf ((z (third i c)).bind Sum.getLeft?)).map (g, ·) := by
        rw [said, Run.base, note]
        simp only [update_self, Option.bind_some]
        rw [show (z (third i c)).bind Sum.getLeft? = out (third i c) from (kp one.le).2 ▸ Bind.plain_left c hi m₂ out]
        congr 2
        show update r.run.sent _ (update _ i out) 1 i _ = _
        rw [one, update_self, update_self]
      simp only [digestOf, one, one', Option.isSome_some, and_self, if_true, flat, Bind.byFunction, map_pure, pure_bind, bind_map_left,
        Option.map_some, serve_seq, oracle_serve, map_bind, signs, sd]
      congr 1
      funext g
      rcases hw : ctsOf ((z (third i c)).bind Sum.getLeft?) with _ | w
      all_goals
        simp only [Option.map_none, Option.map_some, Option.elim, serve_pure, Signed.shut_serve, map_pure, pure_bind, bind_map_left,
          Functor.map_map, bind_pure_comp, List.map_set, kept, sd, lv, one, hw]
        rfl
  · have one' : ¬ ((low r).run.party i).stage = 1 := one
    have kept : keptOf c (nextRun c code pk s r i bad peer ik d msg y none) =
        { keptOf c r with own := (nextRun c code pk s r i bad peer ik d msg y none).note.own } := by
      obtain ⟨a₁, -, a₃⟩ := Bind.noteAfter_late c bad peer (srcOf c s i msg (Ok c code pk r i d msg)) y.1 i one
        (Checks c (s.map Run.base) r.base i d (srcOf c s i msg (Ok c code pk r i d msg))) r.note.toNote none
      unfold keptOf
      congr 1
      exact funext fun j => said_next (.inl one)
    have own : (nextRun c code pk s r i bad peer ik d msg y none).note.own = if (r.run.party i).stage = 0 then
        update r.note.own i (helloOf ((y.1.bind (· c)).bind Sum.getLeft?)) else r.note.own := by
      show (noteAfter c i bad peer _ y.1 (r.run.party i).stage _ r.note.toNote none).own = _
      rw [noteAfter, if_neg one]
      split_ifs <;> rfl
    simp only [digestOf, one, one', false_and, if_false, pure_bind, signs, Option.elim, map_pure, Option.map_none]
    rcases hy.1 with rfl | ⟨z, out, st', rfl, f, kp⟩
    · have z : (r.run.party i).stage ≠ 0 := fun x => by cases hy.2.1 x
      simp only [Option.map_none, serve_pure, map_pure]
      rw [same none (by rw [kept, own, if_neg z]; rfl), List.map_set, lv]
      rfl
    · simp only [Option.map_some, serve_pure, map_pure, List.map_set, lv, kept, own]
      have : (if (r.run.party i).stage = 0 then update r.note.own i (helloOf (((some z).bind (· c)).bind Sum.getLeft?)) else r.note.own) =
          update r.note.own i ((r.note.own i).or (helloOf ((z c).bind Sum.getLeft?))) := by
        split
        · next x => rw [show r.note.own i = none from (t r hr i fun a => live (.inl a)).1 x]; rfl
        · next x =>
          obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (good.sent (Nat.one_le_iff_ne_zero.2 x))
          rw [show r.note.own i = some v from hv, Option.some_or, ← show r.note.own i = some v from hv, update_eq_self]
      rw [this]
      rfl
/-- Each answer is one of the layer over the game below, or it notes a forged message. -/
theorem step (h : Plain Γ code) {s : Runs G κ Γ Yb L} (t : Inv c s) (n : ∀ j, ¬ Hit s j) (x) :
    (fun y => (y.1, y.2.map (keptOf c), y.2.map low)) <$> keyed c code C nm Mac F expandA dg ks x s =
      below c code C nm Mac F expandA dg ks x (s.map (keptOf c), s.map low) ∨
    Leaves (fun y => ∃ j, Hit y.2 j) (keyed c code C nm Mac F expandA dg ks x s) := by
  have runs : (s.map low).map Bind.Run.run = s.map Run.run := by rw [List.map_map]; rfl
  rcases x with x | i | ⟨i, m | ⟨k, x, cts⟩⟩ | ρ | ⟨k, i, bad, peer, ik, d, msg, xs⟩ | ⟨k, i⟩ | ⟨k, i, p, x⟩ | ⟨k, i⟩ | ⟨k, i⟩
  · exact .inl rfl
  · exact .inl rfl
  · refine .inl ?_
    simp only [keyed, hostBy, pre, below, layer, pure_bind]
    split
    · rfl
    · simp only [Option.elim, serve_map, Signed.shut_serve, Functor.map_map]; rfl
  · refine .inl ?_
    simp only [keyed, hostBy, pre, below, layer, List.getElem?_map]
    rcases e : s[k]? with _ | r
    · rfl
    simp only [Option.map_some, Option.isNone_some, Bool.false_eq_true, false_or]
    split
    · rfl
    obtain ⟨l, e₁⟩ := List.getElem?_eq_some_iff.1 (show (s.map (keptOf c))[k]? = some (keptOf c r) by rw [List.getElem?_map, e]; rfl)
    obtain ⟨l', e₂⟩ := List.getElem?_eq_some_iff.1 (show (s.map low)[k]? = some (low r) by rw [List.getElem?_map, e]; rfl)
    have a₁ (g) : (s.set k (lend r x g)).map (keptOf c) = s.map (keptOf c) := by
      rw [List.map_set, show keptOf c (lend r x g) = keptOf c r from rfl, ← e₁, List.set_getElem_self]
    have a₂ (g) : (s.set k (lend r x g)).map low = s.map low := by
      rw [List.map_set, show low (lend r x g) = low r from rfl, ← e₂, List.set_getElem_self]
    simp only [bind_map_left, map_bind, Option.elim, Functor.map_map, serve_seq, oracle_serve, serve_map, Signed.shut_serve, a₁, a₂]
    rfl
  · refine .inl ?_
    simp only [keyed, hostBy, pre, below, layer, askBind, serve_map, serve_call, hostOn, bind_map_left, Option.elim, map_pure,
      bind_pure_comp, Functor.map_map, List.map_append]
    rfl
  · rcases e : s[k]? with _ | r
    · refine .inl ?_
      simp only [keyed, hostBy, pre, below, layer, e, List.getElem?_map, Option.map_none]
      rfl
    by_cases no : i = c ∨ (r.run.party i).done
    · refine .inl ?_
      have no' : i = c ∨ ((low r).run.party i).done := no
      simp only [keyed, hostBy, pre, below, layer, e, List.getElem?_map, Option.map_some, if_pos no, check_eq c _ h, shut_pure, pure_bind,
        serve_seq, askBind, serve_call, hostOn, if_pos no']
      rfl
    by_cases f : Ok c code (fun j => (ks j).1) r i d msg ∧ srcOf c s i msg (Ok c code (fun j => (ks j).1) r i d msg) = none
    swap
    · exact .inl (deliver_step c C nm Mac F expandA dg ks h t.1 (t.2 n) e (fun a => no (.inl a)) (fun a => no (.inr a)) _ _ _ _ _ _ f)
    refine .inr ?_
    simp only [keyed, hostBy, pre, e, if_neg no, bind_assoc, bind_map_left]
    refine leaves_bind (leaves_all (P := fun _ => True) (fun _ => trivial) _) fun y _ =>
      leaves_bind (leaves_all (P := fun _ => True) (fun _ => trivial) _) fun g _ => leaves_map _ (leaves_all (fun _ =>
        ⟨i, _, List.mem_of_getElem? (List.getElem?_set_self (List.getElem?_eq_some_iff.1 e).1), ?_⟩) _)
    obtain ⟨w, rfl, -⟩ := id f.1.2
    show Option.isSome ((if _ then _ else _ : Party → Option (Said κ × Γ.Sig)) i) = true
    rw [if_pos f, update_self]
    rfl
  iterate 3
    refine .inl ?_
    simp only [keyed, hostBy, pre, below, layer, askBind, serve_map, serve_call, hostOn, runs]
    rfl
  refine .inl ?_
  simp only [keyed, hostBy, pre, below, layer, askBind, serve_map, serve_call, hostOn, List.getElem?_map]
  rcases e : s[k]? with _ | r
  · rfl
  simp only [Option.map_some]
  split
  · rfl
  simp only [pure_bind, Option.elim, map_pure, List.map_set]
  obtain ⟨l, e'⟩ := List.getElem?_eq_some_iff.1 (show (s.map (keptOf c))[k]? = some (keptOf c r) by rw [List.getElem?_map, e]; rfl)
  rw [show keptOf c (openAt r i) = keptOf c r from rfl, ← e', List.set_getElem_self]
  rfl
theorem chance_eq (h : Plain Γ code) (E : α → List (Note κ Γ) → Prop) (B : Adversary G κ Γ Yb α) :
    chance c code C nm Mac F expandA dg E B = (Env.random Call.law).Pr (keys c >>= fun ks =>
      (fun y => E y.1 (y.2.map Run.note)) <$> B.serve (keyed c code C nm Mac F expandA dg ks) []) := by
  rw [chance, play_eq c C nm Mac F expandA dg h, map_bind]
theorem keys_serve {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (g : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) :
    (keys c : Prog Q R (Party → Γ.PK × Γ.SK)).serve g s = (·, s) <$> keys c := by
  simp only [keys, serve_seq, Signed.shut_serve, bind_map_left, serve_pure, map_bind, map_pure]
/-- An event of the runs below, with no forged message. -/
theorem strip_le (h : Plain Γ code) (E : α → Bind.Runs G κ Yb L → Prop) (B : Adversary G κ Γ Yb α) :
    (Env.random Call.law).Pr ((fun y => E y.1 (y.2.map low) ∧ ∀ j, ¬ Hit y.2 j) <$> play c code C nm Mac F expandA dg B) ≤
      (Env.random Call.law).Pr ((fun y => E y.1 y.2) <$>
        (strip c code dg B).serve (hostOn c C nm Mac F expandA flat fun _ => draws) []) := by
  rw [play_eq c C nm Mac F expandA dg h, strip, serve_seq, keys_serve, bind_map_left, map_bind, map_bind]
  refine Prog.Below.pr (Prog.Below.right _ fun ks => ?_) _
  rw [serve_map, serve_serve_pair, Functor.map_map, Functor.map_map]
  refine Bind.until_lost (h' := below c code C nm Mac F expandA dg ks) (I := Inv c) (I' := fun _ => True) (Lost := fun s => ∃ j, Hit s j)
    (Near := fun s u => u = (s.map (keptOf c), s.map low)) (E := fun a s => E a (s.map low) ∧ ∀ j, ¬ Hit s j) (E' := fun a u => E a u.2)
    (fun x s i => leaves_mono (hostBy_next c code _ C nm Mac F expandA dg _ x s) fun _ ⟨_, m⟩ => ⟨m.inv i, fun ⟨j, a⟩ => ⟨j, m.hit a⟩⟩)
    (fun _ _ _ => leaves_all (fun _ => trivial) _) (fun x s u i _ n => ?_) (fun _ _ _ ⟨j, a⟩ e => e.2 j a)
    (fun _ _ _ n e => n ▸ e.1) B inv_nil trivial rfl
  by_cases f : ∃ j, Hit s j
  · exact .inr (leaves_mono (hostBy_next c code _ C nm Mac F expandA dg _ x s) fun _ ⟨_, m⟩ => f.imp fun _ => m.hit)
  refine (step c C nm Mac F expandA dg ks h i (not_exists.1 f) x).imp_left fun e => ?_
  rw [n, ← e]
  have := Lock.all (Rel := fun y (y' : _ × List (Kept κ) × Bind.Runs G κ Yb L) => y.1 = y'.1 ∧ y'.2 = (y.2.map (keptOf c), y.2.map low))
    (keyed c code C nm Mac F expandA dg ks x s) (f := id) (g := fun y => (y.1, y.2.map (keptOf c), y.2.map low)) fun _ => ⟨rfl, rfl⟩
  rwa [id_map] at this
omit [Fintype Yb] [Nonempty Yb] in
theorem low_notes (s : List (Run G κ Γ Y)) : (s.map low).map Bind.Run.note = (bases (s.map Run.note)).map level := by
  simp only [bases, List.map_map]; rfl
theorem strips : Strips := by
  intro G κ Γ Yb _ _ L C nm Mac F expandA c code dg α E B h
  have := strip_le c C nm Mac F expandA dg h (fun a b => E a (b.map Bind.Run.note)) B
  rw [Bind.chance_eq, chance]
  simpa only [low_notes, forged_iff, not_exists] using this
end Nunatak.Engine.Keygen.Signed
