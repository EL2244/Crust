import MoulinUnaided.Proof.Released.PathNever
import MoulinUnaided.Proof.Released.Twins
/-! # On the engine, the game with late notes covers the game with early notes -/
noncomputable section
namespace MoulinUnaided.Joined.Late
open Common Common.Threshold Common.Channels Moulin Classical Function Finset
open Moulin.Engine (Crs World Tossed Top Face)
open IdealSigner (Oracle)
set_option linter.auxLemma false
variable {Z : Members} {C : Finset ℕ} {R : ℕ} {Q : Caps}

/-! ## What a step does to the runs of attempts -/
section
variable {i n : ℕ} {m m₀ : Machine}
def On (m : Machine) (n : ℕ) : Prop := ∃ sid a msg c L, m.runs n = some (.online sid a msg c L)
/-- The party is in the set of each batch that it runs or holds. -/
structure Inside (i : ℕ) (m : Machine) : Prop where
  loaded : ∀ sid b, m.loaded sid = some b → i ∈ b.task.S
  batch : ∀ n sid t old h L, m.runs n = some (.batch sid t old h L) → i ∈ t.S
structure Soft (i : ℕ) (m₀ m : Machine) : Prop where (old : ∀ n, On m n → On m₀ n) (inside : Inside i m)
abbrev Calm (i : ℕ) (m₀ : Machine) (p : Machine.Result) := Leaves (fun r => Soft i m₀ r.2 ∧ Released.Bare r.1.2) p
theorem Soft.set (h : Soft i m₀ m) {r : Option Run} (run : ∀ sid a msg c L, r = some (.online sid a msg c L) → On m₀ n)
    (b : ∀ sid t old x L, r = some (.batch sid t old x L) → i ∈ t.S) : Soft i m₀ (m.set n r) := by
  refine ⟨fun k ⟨_, _, _, _, _, q⟩ => ?_, h.inside.loaded, fun k _ _ _ _ _ q => ?_⟩
  · rcases Released.set_online q with ⟨rfl, u⟩ | ⟨-, u⟩
    exacts [run _ _ _ _ _ u, h.old _ ⟨_, _, _, _, _, u⟩]
  · by_cases c : k = n
    · subst c; exact b _ _ _ _ _ (by simpa only [Machine.set, update_self] using q)
    · exact h.inside.batch _ _ _ _ _ _ ((update_of_ne c ..).symm.trans q)
theorem Soft.store (h : Soft i m₀ m) {sid x} : Soft i m₀ (m.store n sid x) :=
  let s := h.set (n := n) (r := none) nofun nofun; ⟨s.old, s.inside.loaded, s.inside.batch⟩
theorem Soft.fetch (h : Soft i m₀ m) {β : Type} {P : β → Prop} {sid t new} {k : Option Machine → Party β} (no : Leaves P (k none))
    (yes : ∀ m', Soft i m₀ m' → Leaves P (k (some m'))) : Leaves P (m.fetch sid t new >>= k) := fun r => by
  cases r; exacts [no, yes _ ⟨h.old, h.inside.loaded, h.inside.batch⟩]
open Released (bare_nil)
variable (h : Soft i m₀ m)
include h
theorem keying_calm (sid t L) : Calm i m₀ (m.keying i n sid t L) := by
  have next {L'} : Soft i m₀ (m.set n (Run.keying sid t L')) := h.set nofun nofun
  have stop := h.set (n := n) (r := none) nofun nofun
  unfold Machine.keying Machine.given
  dsimp only
  split
  all_goals repeat' first
    | exact ⟨next, bare_nil⟩ | exact ⟨h, bare_nil⟩ | exact ⟨stop, bare_nil⟩ | exact ⟨h.store, fun _ => by simp⟩
    | refine Core.leaves_seq _ fun _ => ?_ | split
theorem batch_calm (sid t old x L) (p : i ∈ t.S) : Calm i m₀ (m.batch i n sid t old x L) := by
  have next {L'} : Soft i m₀ (m.set n (Run.batch sid t old x L')) := h.set nofun fun _ _ _ _ _ y => by cases y; exact p
  have stop := h.set (n := n) (r := none) nofun nofun
  have load {D dw} : Soft i m₀ { m.set n none with loaded := update m.loaded sid (some ⟨t, n, old, x, D, dw⟩) } := by
    refine ⟨stop.old, fun j b y => ?_, stop.inside.batch⟩
    by_cases c : j = sid
    · subst c; cases (update_self ..).symm.trans y; exact p
    · exact h.inside.loaded j b ((update_of_ne c ..).symm.trans y)
  unfold Machine.batch Machine.given
  dsimp only
  split
  all_goals repeat' first
    | exact ⟨next, bare_nil⟩ | exact ⟨h, bare_nil⟩ | exact ⟨load, bare_nil⟩ | refine Core.leaves_seq _ fun _ => ?_ | split
theorem join_calm (sid t x l L) : Calm i m₀ (m.join n sid t x l L) := by
  unfold Machine.join Machine.given
  split
  · refine Core.leaves_seq _ fun _ => ?_
    split
    exacts [h.fetch ⟨h, bare_nil⟩ fun _ h => Core.leaves_seq _ fun _ => ⟨h.set nofun nofun, bare_nil⟩, ⟨h, bare_nil⟩]
  all_goals repeat' first
    | exact ⟨h, bare_nil⟩ | exact ⟨h.store, fun _ => by simp⟩ | refine Core.leaves_seq _ fun _ => ?_ | split
attribute [local irreducible] pick assemble digest in
theorem gather_calm (key msg k pub W Z) : Calm i m₀ (m.gather n key msg k pub W Z) := by
  unfold Machine.gather
  refine Core.leaves_seq _ fun _ => Core.leaves_seq _ fun _ => Core.leaves_seq _ fun r => ?_
  cases r
  exacts [⟨h, bare_nil⟩, Core.leaves_seq _ fun _ => ⟨h.set (r := none) nofun nofun, fun _ => by simp⟩]
attribute [local irreducible] pick digest Attempt.openV Attempt.openW Attempt.openCheck Attempt.respond in
theorem online_calm {sid a msg c y L} (run : On m₀ n) : Calm i m₀ (m.online i n sid a msg c (y :: L)) := by
  have next {c' L'} : Soft i m₀ (m.set n (Run.online sid a msg c' L')) := h.set (fun _ _ _ _ _ _ => run) nofun
  have stop := h.set (n := n) (r := none) nofun nofun
  unfold Machine.online
  cases m.loaded sid with
  | none => exact ⟨h, bare_nil⟩
  | some b =>
    refine Core.leaves_seq _ fun _ => ?_
    dsimp only
    split
    · contradiction
    all_goals repeat' first
      | exact ⟨next, bare_nil⟩ | exact ⟨h, bare_nil⟩ | exact ⟨stop, bare_nil⟩ | refine Core.leaves_seq _ fun _ => ?_ | split
end
variable {bad : ℕ → Prop} {i n : ℕ} {m : Machine}
theorem fetch_inside (sid t) (z : Sh) : Leaves (fun r => r.1.isSome → i ∈ t.S) (link Q bad i (.inl (.inr (.fetch sid t false))) z) := by
  obtain ⟨⟨b, s⟩, B⟩ := z
  simp only [link, Protocol.route, Prog.serve, Scheme.link, Prep.answer]
  refine Leaves.bind (P := fun r => r.1.isSome → i ∈ t.S) (Leaves.map _ ?_) fun _ => id
  cases q : b.may bad i sid t false with
  | none => exact nofun
  | some N =>
    refine Core.leaves_seq _ fun _ _ => ?_
    obtain ⟨x, -, q⟩ := Option.bind_eq_some_iff.1 q
    simpa using (Option.ite_none_right_eq_some.1 q).1.2.2.2
attribute [local irreducible] Machine.gather Machine.keying Machine.join Machine.batch Machine.online in
/-- A step on anything but a request starts no attempt and notes no release. -/
theorem step_calm (H : Inside i m) {x : Command τ ⊕ In} (hx : ∀ r, x ≠ .inl (.sign r)) (z : Sh) :
    Leaves (fun r => Soft i m r.1.2 ∧ Released.Bare r.1.1.2) ((m.step i n x).serve (link Q bad i) z) := by
  have same : Soft i m m := ⟨fun _ => id, H⟩
  have up {p} (h : Calm i m p) (z) := Witness.leaves_fst h (link Q bad i) z
  have still := And.intro same Released.bare_nil
  rcases x with c | y
  · show Leaves _ ((m.start i n c).serve _ z)
    unfold Machine.start
    split
    · refine up ?_ z; exact same.fetch still fun _ s => keying_calm s ..
    · exact ⟨same.set nofun nofun, Released.bare_nil⟩
    · split_ifs
      swap; · exact still
      refine up ?_ z; exact same.fetch still fun _ s => keying_calm s ..
    · rename_i old _ _
      cases m.stored old with
      | none => exact still
      | some x =>
        refine Leaves.bind (fetch_inside ..) fun r q => ?_
        obtain ⟨_ | f, z⟩ := r
        · exact still
        show Leaves _ (Prog.serve _ (Machine.batch i n _ _ _ _ _ []) z)
        refine up (batch_calm ?_ _ _ _ _ _ (q rfl)) z
        exact ⟨same.old, H.loaded, H.batch⟩
    · exact (hx _ rfl).elim
    · exact ⟨same.set nofun nofun, Released.bare_nil⟩
    · exact still
  · refine up ?_ z
    unfold Machine.step
    dsimp only
    split
    · exact keying_calm same ..
    · exact join_calm same ..
    · rename_i v; exact batch_calm same _ _ _ _ _ (H.batch _ _ _ _ _ _ v)
    · rename_i v; exact online_calm same ⟨_, _, _, _, _, v⟩
    · exact gather_calm same ..
    · exact still
/-- A request is refused, or taken with two acts and the note of release. -/
theorem step_sign (H : Inside i m) (hon : ¬ bad i) (r : Request τ) (z : Sh) : Leaves (fun u => u = (((none, []), m), z) ∨
    u.1.1.2 = [.release []] ∧ i ∈ r.signers ∧ u.2.2.heads ≠ [] ∧ Inside i u.1.2 ∧ ∀ k, On u.1.2 k → k = n ∨ On m k)
    ((m.step i n (.inl (.sign r))).serve (link Q bad i) z) := by
  show Leaves _ ((m.start i n (.sign r)).serve _ z)
  obtain ⟨h, S, msg, aux⟩ := r
  cases aux <;> simp only [Machine.start] <;> try exact .inl rfl
  split_ifs with v
  swap; · exact .inl rfl
  obtain ⟨⟨b, ld, -, rfl⟩, -⟩ := v
  unfold Machine.online
  rw [show Machine.loaded _ _ = _ from ld]
  refine Leaves.bind (Leaves.of_forall (fun _ => trivial) _) fun u _ => ?_
  simp only [act, Prog.bind_eq, Prog.bind, Prog.serve, link_act, if_neg hon]
  refine .inr ⟨rfl, H.loaded _ _ ld, by simp [Board.act, hon], ⟨H.loaded, fun k _ _ _ _ _ q => ?_⟩, fun k ⟨_, _, _, _, _, q⟩ => ?_⟩
  · by_cases c : k = n
    · subst c; cases (update_self ..).symm.trans q
    · exact H.batch _ _ _ _ _ _ ((update_of_ne c ..).symm.trans q)
  · exact (Released.set_online q).imp (·.1) fun q => ⟨_, _, _, _, _, q.2⟩

/-! ## The list of acts -/
def pre (b : Acts) (z : Sh) : Sh := (z.1, { z.2 with heads := b ++ z.2.heads })
theorem link_pre (b y) (z : Sh) : link Q bad i y (pre b z) = (fun r => (r.1, pre b r.2)) <$> link Q bad i y z := by
  rcases y with (x | y) | y
  · rw [link_oracle, link_oracle]; rfl
  · simp only [link, Protocol.route, Prog.serve, Scheme.link]
    simp only [← bind_pure_comp, Prog.bind_eq]; (repeat erw [Prog.bind_assoc]); rfl
  · rw [link_act, link_act]
    split_ifs; · rfl
    refine congrArg Prog.ret ?_
    cases y <;> simp only [Board.act, pre, List.append_assoc]
    all_goals first | rfl | (split <;> (try split_ifs) <;> first | rfl | contradiction)
theorem serve_pre {α : Type} (b) (p : Party α) (z : Sh) : p.serve (link Q bad i) (pre b z) = (fun r => (r.1, pre b r.2)) <$> p.serve (link Q bad i) z := by
  induction p generalizing z with
  | ret a => rfl
  | draw d k ih => exact congrArg (Prog.draw d) (funext fun x => ih x z)
  | ask y k ih =>
    show (link Q bad i y (pre b z) >>= _) = _ <$> (link Q bad i y z >>= _)
    rw [link_pre, bind_map_left, _root_.map_bind]
    exact congrArg _ (funext fun r => ih r.1 r.2)

/-! ## One move in both games -/
/-- The late state has another log, and the board has shown its acts. -/
def later (c : Cfg Q) (w : Log (scheme Q)) : Cfg Q := ⟨w, c.state, c.shared.1, { c.shared.2 with heads := [] }⟩
structure Inv (c : Cfg Q) (w : Log (scheme Q)) : Prop where
  inside : ∀ i, Inside i (c.state i)
  first : ∀ i n, On (c.state i) n → c.log.Noted i n (.release [])
  signer : ∀ i n y, c.log.Noted i n (.release y) → ∃ r, c.log.Started i n (.sign r) ∧ i ∈ r.signers
  one : ∀ i n t t', c.log.Started i n t → c.log.Started i n t' → t = t'
  near : Released.Near c.log w
  late : ∀ i n y, w.Noted i n (.release y) → c.log.Noted i n (.release [])
def Beside (c : Cfg Q) (u : Acts × Cfg Q) : Prop := ∃ w, u = (c.shared.2.heads, later c w) ∧ Inv c w
variable {c : Cfg Q} {w : Log (scheme Q)}
open Released (started_add noted_add corrupt_add) in
theorem Inv.step (I : Inv c w) {x o l m z} (new : x.isLeft → ∀ t, ¬ c.log.Started i n t) (ins : Inside i m)
    (h : (∀ k, On m k → On (c.state i) k) ∧ Released.Bare l ∨ ∃ r, x = .inl (.sign r) ∧ l = [.release []] ∧ i ∈ r.signers ∧ ∀ k, On m k → k = n ∨ On (c.state i) k) :
    Inv ⟨c.log.add (.step i n x o l), @update _ _ (fun _ _ => propDecidable _) c.state i m, z⟩ (w.add (.step i n x o (Released.notes n x (c.state i) l))) := by
  have up {j k y} (q : c.log.Noted j k y) : (c.log.add (.step i n x o l)).Noted j k y := noted_add.2 (.inl q)
  have st {P : ℕ → Machine → Prop} (j) (h₁ : P i m) (h₂ : P j (c.state j)) : P j (@update _ _ (fun _ _ => propDecidable _) c.state i m j) := by
    by_cases e : j = i
    · subst e; rw [@update_self _ _ (fun _ _ => propDecidable _)]; exact h₁
    · rw [@update_of_ne _ _ (fun _ _ => propDecidable _) _ _ e]; exact h₂
  refine ⟨fun j => st (P := Inside) j ins (I.inside j), fun j k => st (P := fun j m => On m k → (c.log.add (.step i n x o l)).Noted j k (.release [])) j
    (fun q => ?_) fun q => up (I.first _ _ q), fun j k y q => ?_, fun j k t t' q q' => ?_,
    ⟨rfl, rfl, rfl, ⟨corrupt_add.trans (I.near.twin.1.trans corrupt_add.symm), ?_⟩, fun j k => ?_⟩, fun j k y q => ?_⟩
  · rcases h with h | ⟨r, -, rfl, -, h⟩
    · exact up (I.first _ _ (h.1 k q))
    · exact (h k q).elim (fun e => noted_add.2 (.inr ⟨rfl, e, List.mem_cons_self⟩)) fun q => up (I.first _ _ q)
  · rcases noted_add.1 q with v | ⟨rfl, rfl, v⟩
    · exact (I.signer _ _ _ v).imp fun _ => .imp_left fun q => started_add.2 (.inl q)
    rcases h with h | ⟨r, e, -, mem, -⟩
    exacts [(h.2 _ v).elim, ⟨r, started_add.2 (.inr ⟨rfl, rfl, e⟩), mem⟩]
  · rcases started_add.1 q with v | ⟨e₁, e₂, v⟩ <;> rcases started_add.1 q' with v' | ⟨e₃, e₄, v'⟩
    · exact I.one _ _ _ _ v v'
    · exact (new (by rw [v']; rfl) _ (e₃ ▸ e₄ ▸ v)).elim
    · exact (new (by rw [v]; rfl) _ (e₁ ▸ e₂ ▸ v')).elim
    · exact Sum.inl.inj (v.symm.trans v')
  · funext j k t; exact propext (started_add.trans (I.near.twin.2 ▸ started_add.symm))
  · simp only [Released.notes_add, List.filter_append, I.near.notes]
    split_ifs; exacts [by rw [Released.filter_notes], rfl]
  · rcases noted_add.1 q with v | ⟨rfl, rfl, v⟩
    · exact up (I.late _ _ _ v)
    · exact up (I.first _ _ (Released.releases_some (Released.release_mem v)))
theorem earlier_eq {x acts m l} (b : Released.Bare l) (h : (∃ r, x = .inl (.sign r)) → acts = []) : earlier x acts (Released.notes n x m l) = l := by
  unfold earlier
  change List.filter Released.plainNote _ ++ _ = l
  rw [Released.filter_notes, if_neg, List.append_nil, List.filter_eq_self]
  · intro y hy; cases y <;> first | rfl | exact (b _ hy).elim
  · rintro ⟨u, v⟩
    rcases x with (_ | _ | r | _ | _) | _ <;> first | cases u | skip
    exact v (h ⟨r, rfl⟩)
theorem look_heads (live) (c : Cfg Q) : gate Q live (answer Q) (.ideal none (.inr (.inr .heads))) c =
    pure (some c.shared.2.heads, { c with shared := (c.shared.1, { c.shared.2 with heads := [] }) }) := by
  rw [show gate Q live (answer Q) (.ideal none (.inr (.inr .heads))) _ = (model Q).answer _ _ from if_pos trivial]
  simp only [Model.answer, Option.not_mem_none, false_imp_iff, implies_true, if_true]; rfl
theorem noting_step (live x b) (g : Cfg Q) : (noting Q (.step i n x) b).serve (gate Q live (answer Q)) g = gate Q live (answer Q) (.step i n x) g >>= fun r =>
    pure ((r.1.map fun o => (o.1, earlier x r.2.shared.2.heads o.2), b ++ r.2.shared.2.heads),
      { r.2 with shared := (r.2.shared.1, { r.2.shared.2 with heads := [] }) }) := by
  rw [noting, serve_seq, serve_call]
  refine congrArg _ (funext fun r => ?_)
  rw [serve_seq, serve_call]; erw [look_heads]; rfl
open Many in
theorem Inv.move (I : Inv c w) (live x) : Half (fun a b => a.1 = b.1.1 ∧ Beside a.2 (b.1.2, b.2)) (gate Q live (model Q).answer x c)
    ((noting Q x c.shared.2.heads).serve (gate Q live (answer Q)) (later c w)) := by
  have same : Beside c (c.shared.2.heads, later c w) := ⟨w, rfl, I⟩
  cases x with
  | oracle z => exact .ask z fun _ => .ret ⟨rfl, same⟩
  | corrupt i =>
    simp only [noting, serve_map, serve_call, gate, answer, Model.answer, model, capped, Model.static, false_and, if_false]
    exact .ret ⟨rfl, same⟩
  | ideal k y =>
    have e : (∀ i ∈ k, (later c w).log.Corrupt i) ↔ ∀ i ∈ k, c.log.Corrupt i := by simp only [later, I.near.twin.1]
    have keep (z) : Inv { c with shared := z } w := ⟨I.inside, I.first, I.signer, I.one, I.near, I.late⟩
    by_cases ok : Open Q live (.ideal k y) ∧ ∀ i ∈ k, c.log.Corrupt i
    swap
    · have no {g : Cfg Q} (e : (∀ i ∈ k, g.log.Corrupt i) ↔ ∀ i ∈ k, c.log.Corrupt i) :
          gate Q live (model Q).answer (.ideal k y) g = pure (none, g) := by
        simp only [gate, Model.answer]; split_ifs with u v; exacts [(ok ⟨u, e.1 v⟩).elim, rfl, rfl]
      have no' : gate Q live (answer Q) (.ideal k y) (later c w) = pure (none, later c w) := no e
      rw [no .rfl]
      rcases y with _ | _ | _ | _ | _ | _ <;> simp only [noting, serve_map, serve_call, no'] <;> exact .ret ⟨rfl, same⟩
    have yes {g : Cfg Q} (e : ∀ i ∈ k, g.log.Corrupt i) : gate Q live (model Q).answer (.ideal k y) g =
        (fun r => (some r.1, { g with shared := r.2 })) <$> (scheme Q).ideal g.log.Corrupt k y g.shared := (if_pos ok.1).trans (if_pos e)
    have yes' : gate Q live (answer Q) (.ideal k y) (later c w) = _ := yes (e.2 ok.2)
    rw [yes ok.2]
    have co : (later c w).log.Corrupt = c.log.Corrupt := I.near.twin.1.symm
    rcases y with y | y | _ | _ | _ | _ <;> simp only [noting, serve_map, serve_call, yes', co]
    · simp only [Functor.map_map]
      exact (Half.refl _).map fun _ _ e => e ▸ ⟨rfl, w, rfl, keep _⟩
    · rcases k with _ | j
      · exact .ret ⟨rfl, same⟩
      · simp only [if_pos (ok.2 j rfl)]; exact .ret ⟨rfl, same⟩
    all_goals exact .ret ⟨rfl, w, rfl, keep _⟩
  | step i n x =>
    have e : (¬ (later c w).log.Corrupt i ∧ (model Q).allows (later c w).log i n x ∧ (x.isLeft → ∀ t, ¬ (later c w).log.Started i n t)) ↔
        ¬ c.log.Corrupt i ∧ (model Q).allows c.log i n x ∧ (x.isLeft → ∀ t, ¬ c.log.Started i n t) := by
      simp only [later, model, capped, ← I.near.twin.1, ← I.near.twin.2]
    have stop : Beside c (c.shared.2.heads ++ [], later c w) := by rw [List.append_nil]; exact same
    rw [noting_step]
    by_cases ho : Open Q live (.step i n x)
    swap; · simp only [gate, if_neg ho]; exact .ret ⟨rfl, stop⟩
    rw [gate_open ho, gate_open ho, answer_step, step_eq, step_eq]
    by_cases q : ¬ c.log.Corrupt i ∧ (model Q).allows c.log i n x ∧ (x.isLeft → ∀ t, ¬ c.log.Started i n t)
    swap; · rw [if_neg q, if_neg (mt e.1 q)]; exact .ret ⟨rfl, stop⟩
    rw [if_pos q, if_pos (e.2 q)]
    refine .draw _ fun _ => ?_
    have sh : c.shared = pre c.shared.2.heads (later c w).shared := by simp only [pre, later, List.append_nil]
    have co : (later c w).log.Corrupt = c.log.Corrupt := I.near.twin.1.symm
    show Half _ (_ <$> Prog.serve _ _ c.shared) ((_ <$> (_ <$> Prog.serve _ _ _)) >>= _)
    rw [co, Functor.map_map, bind_map_left]
    conv => enter [2]; rw [sh, serve_pre, Functor.map_map, map_eq_pure_bind]
    by_cases hx : ∀ r, x ≠ .inl (.sign r)
    · refine ((Half.refl _).leaves (step_calm (I.inside i) hx _)).bind fun u _ ⟨v, s, b⟩ => v ▸ .ret ⟨?_, _, rfl, I.step q.2.2 s.inside (.inl ⟨s.old, b⟩)⟩
      exact congrArg (fun l => some (_, l)) (earlier_eq b fun ⟨r, e⟩ => (hx r e).elim).symm
    push Not at hx
    obtain ⟨r, rfl⟩ := hx
    refine ((Half.refl _).leaves (step_sign (I.inside i) q.1 r _)).bind fun u _ ⟨v, s⟩ => v ▸ ?_
    rcases s with rfl | ⟨l, mem, act, ins, run⟩
    · exact .ret ⟨congrArg (fun l => some (_, l)) (earlier_eq Released.bare_nil fun _ => rfl).symm, _, rfl,
        I.step q.2.2 (I.inside i) (.inl ⟨fun _ => id, Released.bare_nil⟩)⟩
    · refine .ret ⟨congrArg (fun l => some (_, l)) ?_, _, rfl, I.step q.2.2 ins (.inr ⟨r, rfl, l, mem, run⟩)⟩
      show u.1.1.2 = earlier _ u.2.2.heads (Released.notes n _ _ u.1.1.2)
      rw [l, earlier, if_pos ⟨rfl, act⟩]; rfl

/-! ## The engine's moves -/
attribute [local irreducible] Prog.Same handed Engine.crs
section
variable {G : Engine.Setup} {F F' : Face G} {O σ : Type} {RO : O → Type}
theorem engine_heq (e : F = F') (ρ s w) {y : Engine.Move F} {y' : Engine.Move F'} (hy : HEq y y')
    {H : (x : Top F) → σ → Prog O RO (x.Reply F × σ)} {H' : (x : Top F') → σ → Prog O RO (x.Reply F' × σ)} (hH : HEq H H') (z) :
    HEq ((ofCoins (Engine.answer ρ s (Engine.real ρ s) y w)).serve H z) ((ofCoins (Engine.answer ρ s (Engine.real ρ s) y' w)).serve H' z) := by
  subst e; cases hy; cases hH; rfl
theorem calls_coins {X α : Type} {RX : X → Type} {c : X → Bool} {p : Coin.Prog X RX α} {k} (h : Cnt c p k) : (ofCoins p).Calls c k := by
  induction p generalizing k with
  | ret a => trivial
  | coin n f ih => exact fun i => ih i (h i (MoulinUnaided.Witness.mem_unif i))
  | ask x f ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem chance_pr {α : Type} (K : Engine.After F α) (ρ : Engine.Rules G) (A) (p : Prog K.Z K.V Prop)
    (h : Prog.Same ((K.real ρ).play A) ((decide ·) <$> p)) : (K.real ρ).chance A = (Env.random K.ν).Pr p :=
  (chance_real _ _ _ _ h).trans (pr_decide ..).symm
theorem play_eq {α : Type} (K : Engine.After F α) (ρ : Engine.Rules G) (A) {i z} (hi : K.init = pure (i, z)) {win : α → K.σ → Prog K.Z K.V Prop}
    (hl : ∀ a w, K.last a w = (decide ·) <$> win a w) : (K.real ρ).chance A = (Env.random K.ν).Pr (Engine.draws Engine.crs >>= fun s =>
      (A (i, s)).serve (fun y (t : World G × K.σ) => (fun r => (r.1.1, r.1.2, r.2)) <$> (ofCoins (Engine.answer ρ s (Engine.real ρ s) y t.1)).serve K.around t.2)
        (⟨[], [], [], []⟩, z) >>= fun r => win r.1 r.2.2) := by
  refine chance_pr _ _ _ _ ?_
  simp only [Game.play, Hop.play, Engine.After.real, Engine.After.under, (Hop.plays.1 _ _ _).1, hi]
  erw [LawfulMonad.bind_assoc, _root_.map_bind]
  refine Prog.Same.right _ fun s => ?_
  have := (serve_hosts (B := fun _ => True) (φ := fun t : World G × K.σ => ((s, Engine.real ρ s), t))
    (h := fun y t => (fun r => (r.1.1, r.1.2, r.2)) <$> (ofCoins (Engine.answer ρ s (Engine.real ρ s) y t.1)).serve K.around t.2)
    (h' := fun x t => (fun r => (r.1.1, t.1, r.1.2, r.2)) <$> (ofCoins (Engine.answer ρ t.1.1 t.1.2 x t.2.1)).serve K.around t.2.2)
    (mark := fun _ => false) (fun _ _ _ _ => Leaves.of_forall (fun _ => trivial) _) (fun _ _ _ _ => by rw [Functor.map_map])
    (A (i, s)) (Prog.Calls.none _ 0).law (⟨[], [], [], []⟩, z) trivial).left fun r => (fun b => b && @decide True (propDecidable _)) <$> K.last r.1 r.2.2.2
  refine .trans this (.of_eq ?_)
  simp only [bind_map_left, hl, Functor.map_map, decide_true, Bool.and_true]
  erw [_root_.map_bind]
end
variable (s : Crs (Z.setup C R))
theorem face_eq : (Joined.rest Q Z C R).face = (rest Q Z C R).face := by
  delta Engine.Rest.face Engine.Rest.Reply; delta Engine.Rest.Reply.match_1; rfl
/-- The later game with late notes, on the calls of the other game. -/
def host : (x : Top (Joined.rest Q Z C R).face) → (after Q Z C R).σ → Prog Oracle Oracle.Answer (x.Reply _ × (after Q Z C R).σ)
  | .base (.inl x) => (after Q Z C R).around (.base (.inl x))
  | .base (.inr x) => (after Q Z C R).around (.base (.inr x))
  | .draw a l => (after Q Z C R).around (.draw a l)
  | .enter v e => (after Q Z C R).around (.enter v e)
theorem host_heq : HEq (host (Q := Q) (Z := Z) (C := C) (R := R)) (after Q Z C R).around := by
  refine Function.hfunext (congrArg Engine.Top face_eq) fun x x' e => ?_
  rcases x with (x | x) | ⟨a, l⟩ | ⟨v, o⟩
  · obtain rfl : x' = .base (.inl x) := eq_of_heq (e.symm.trans (by delta Engine.Rest.face Engine.Rest.Reply; delta Engine.Rest.Reply.match_1; rfl)); rfl
  · obtain rfl : x' = .base (.inr x) := eq_of_heq (e.symm.trans (by delta Engine.Rest.face Engine.Rest.Reply; delta Engine.Rest.Reply.match_1; rfl)); rfl
  · obtain rfl : x' = .draw a l := eq_of_heq (e.symm.trans (by delta Engine.Rest.face Engine.Rest.Reply; delta Engine.Rest.Reply.match_1; rfl)); rfl
  · obtain rfl : x' = .enter v o := eq_of_heq (e.symm.trans (by delta Engine.Rest.face Engine.Rest.Reply; delta Engine.Rest.Reply.match_1; rfl)); rfl
def lateReal (n : ℕ) (y : Engine.Move (rest Q Z C R).face) (t : Under Q Z C R) : Prog Oracle Oracle.Answer (y.Reply × Under Q Z C R) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (ofCoins (Engine.answer (rules n) s (Engine.real (rules n) s) y t.1)).serve (after Q Z C R).around t.2
theorem late_below (x) (t : Under Q Z C R) : lateReal s n (.base (.inl x)) t =
    (fun r => (some r.1, t.1, (r.2, t.2.1.2), t.2.2)) <$> gate Q t.2.1.2 (answer Q) x t.2.1.1 := by
  rw [lateReal, Engine.answer, if_pos (show (rest Q Z C R).face.outer (Sum.inl x) from rfl)]
  show _ <$> (((rest Q Z C R).functionality layout (.inl x) t.2).bind _) = _
  simp only [Engine.Rest.functionality]
  simp only [← bind_pure_comp, Prog.bind_eq]; (repeat erw [Prog.bind_assoc]); rfl
theorem late_serve {α : Type} (p : Prog (Move (scheme Q)) Move.Reply α) (w live coins) (g : Cfg Q) :
    (p.via (inGame Q)).serve (lateReal s n) (w, (g, live), coins) = (fun r => (r.1, w, (r.2, live), coins)) <$> p.serve (gate Q live (answer Q)) g := by
  induction p generalizing g with
  | ret a => rfl
  | draw d k ih => exact congrArg (Prog.draw d) (funext fun b => ih b g)
  | ask x k ih =>
    have e : (inGame Q x).serve (lateReal s n) (w, (g, live), coins) = (fun r => (r.1, w, (r.2, live), coins)) <$> gate Q live (answer Q) x g := by
      cases x <;> rw [inGame, serve_map, serve_call, late_below, Functor.map_map] <;> rfl
    show (inGame Q x >>= fun r => (k r).via (inGame Q)).serve _ _ = _ <$> (gate Q live (answer Q) x g >>= _)
    rw [serve_seq, e, bind_map_left, _root_.map_bind]
    exact congrArg _ (funext fun r => ih r.1 r.2)
def Along (b : Acts) (z z' : (Cfg Q × Lives) × Tossed (Z.setup C R)) : Prop := z.1.2 = z'.1.2 ∧ z.2 = z'.2 ∧ Beside z.1.1 (b, z'.1.1)
open Many in
theorem half_serve {X O α σ σ' : Type} {RX : X → Type} {RO : O → Type} {h : (x : X) → σ → Prog O RO (RX x × σ)} {h' : (x : X) → σ' → Prog O RO (RX x × σ')}
    {Rel : σ → σ' → Prop} {L : X → Bool} (step : ∀ x s s', L x = false → Rel s s' → Half (fun r r' => r.1 = r'.1 ∧ Rel r.2 r'.2) (h x s) (h' x s'))
    (q : Prog X RX α) (c : q.Calls L 0) {s s'} (e : Rel s s') : Half (fun r r' => r.1 = r'.1 ∧ Rel r.2 r'.2) (q.serve h s) (q.serve h' s') := by
  induction q generalizing s s' with
  | ret => exact .ret ⟨rfl, e⟩
  | draw d k ih => exact .draw d fun b => ih b (c b) e
  | ask x k ih =>
    have l : L x = false := by cases l : L x; exacts [rfl, absurd c.1 (by simp [l])]
    exact (step x s s' l e).bind fun r r' t => by rw [← t.1]; exact ih _ (by simpa [l] using c.2 r.1) t.2
open Many in
theorem engine_half {y : Engine.Move (Joined.rest Q Z C R).face} (hy : ∀ x, y ≠ .base x) (W b z z') (e : Along b z z') :
    Half (fun r r' => r.1 = r'.1 ∧ Along b r.2 r'.2) ((ofCoins (Engine.answer (rules n) s (Engine.real (rules n) s) y W)).serve (Joined.after Q Z C R).around z)
      ((ofCoins (Engine.answer (rules n) s (Engine.real (rules n) s) y W)).serve host z') := by
  refine half_serve (L := outside) (fun x ⟨⟨c, live⟩, coins⟩ ⟨⟨c', live'⟩, coins'⟩ m ⟨e₁, e₂, w, e₃, I⟩ => ?_) _ (calls_coins
    (cnt_mode (e := outside) (fun _ _ => rfl) (fun _ _ => ⟨le_rfl, fun _ => trivial⟩) (rules n) s (cnt_real (fun _ _ => rfl) (rules n) s) y
      (fun x e => absurd e (hy x)) W)) e
  obtain rfl : live = live' := e₁
  obtain rfl : coins = coins' := e₂
  obtain ⟨rfl, rfl⟩ : b = c.shared.2.heads ∧ c' = later c w := Prod.mk.inj e₃
  have same (coins : Tossed (Z.setup C R)) : Along c.shared.2.heads ((c, live), coins) ((later c w, live), coins) := ⟨rfl, rfl, w, rfl, I⟩
  rcases x with (x | ⟨_ | v, ⟨ρ, pts⟩ | _⟩) | _ | ⟨v, o⟩ <;> first | cases m | skip
  · have toss (g : Cfg Q) : (if coins.length < R then (fun x => (some x, (g, live), (ρ, pts, x) :: coins)) <$> sample (unif Engine.Coin)
        else pure (none, (g, live), coins) : Prog Oracle Oracle.Answer (Option Engine.Coin × (Cfg Q × Lives) × Tossed (Z.setup C R))) = _ := rfl
    refine (congrArg₂ (Half _) (toss c) (toss (later c w))).mp ?_
    generalize unif Engine.Coin = μ
    split_ifs
    · exact .draw μ fun g => .ret (And.intro rfl (same ((ρ, pts, g) :: coins)))
    · exact .ret (And.intro rfl (same coins))
  · exact (Half.refl _).map fun _ _ e => e ▸ ⟨rfl, same _⟩
  · show Half _ ((Joined.rest Q Z C R).handOver v o _) ((rest Q Z C R).handOver v o _)
    rw [Engine.Rest.handOver, Engine.Rest.handOver, if_pos trivial, if_pos trivial]
    show Half _ (_ <$> ite (Takes Q C c.shared.1.1 _ _) _ _) (_ <$> ite (Takes Q C c.shared.1.1 _ _) _ _)
    split_ifs
    exacts [.draw _ fun _ => .ret ⟨rfl, rfl, rfl, w, rfl, I.inside, I.first, I.signer, I.one, I.near, I.late⟩, .ret ⟨rfl, same _⟩]
def Both (t : Under Q Z C R) (u : Acts × Under Q Z C R) : Prop := t.1 = u.2.1 ∧ Along u.1 t.2 u.2.2
open Many in
theorem move_half (y) (t : Under Q Z C R) (u : Acts × Under Q Z C R) (e : Both t u) : Half (fun r r' => r.1 = r'.1 ∧ Both r.2 r'.2) (real s n y t)
    ((fun r => (r.1.1, r.1.2, r.2)) <$> (fromEarly Q y u.1).serve (lateReal s n) u.2) := by
  obtain ⟨W, ⟨c, live⟩, coins⟩ := t
  obtain ⟨b, W', ⟨c', live'⟩, coins'⟩ := u
  obtain ⟨rfl, e⟩ : W = W' ∧ Along b ((c, live), coins) ((c', live'), coins') := e
  have other {y : Engine.Move (Joined.rest Q Z C R).face} {y' : Engine.Move (rest Q Z C R).face} (hy : ∀ x, y ≠ .base x) (q : HEq y y')
      {p : Prog Oracle Oracle.Answer ((y.Reply × World (Z.setup C R)) × (after Q Z C R).σ)}
      (hp : HEq p ((ofCoins (Engine.answer (rules n) s (Engine.real (rules n) s) y' W)).serve (after Q Z C R).around ((c', live'), coins'))) :
      Half (fun r r' => r.1 = r'.1 ∧ Both r.2 r'.2) (real s n y (W, (c, live), coins)) ((fun r => (r.1.1, b, r.1.2, r.2)) <$> p) := by
    rw [← eq_of_heq ((engine_heq face_eq (rules n) s W q host_heq ((c', live'), coins')).trans hp.symm)]
    exact (engine_half (n := n) s hy W b _ _ e).map fun _ _ q => ⟨congrArg Prod.fst q.1, congrArg Prod.snd q.1, q.2⟩
  rcases y with (x | x) | ⟨j, t⟩ | k | ⟨a, d⟩ | ⟨k, v⟩ | ⟨k, r, h, o⟩ | _
  · obtain ⟨e₁, e₂, w, e₃, I⟩ := e
    obtain rfl : live = live' := e₁
    obtain rfl : coins = coins' := e₂
    obtain ⟨rfl, rfl⟩ : b = c.shared.2.heads ∧ c' = later c w := Prod.mk.inj e₃
    rw [← serve_call (real s n), show call _ = below Q Z C R x from rfl, below_real, fromEarly, serve_map, late_serve, Functor.map_map, Functor.map_map]
    exact (I.move live x).map fun _ _ q => ⟨congrArg some q.1, rfl, rfl, rfl, q.2⟩
  · rw [real, Engine.answer, if_neg (show ¬ (Joined.rest Q Z C R).face.outer (.inr x) from nofun)]
    exact .ret ⟨rfl, rfl, e⟩
  all_goals rw [fromEarly, serve_map, serve_call, lateReal, Functor.map_map, Functor.map_map]
  · exact other (y := .start j t) (y' := .start j t) nofun (by delta Engine.Rest.face Engine.Rest.Reply; delta Engine.Rest.Reply.match_1; rfl) .rfl
  · exact other (y := .audit k) (y' := .audit k) nofun (by delta Engine.Rest.face Engine.Rest.Reply; delta Engine.Rest.Reply.match_1; rfl) .rfl
  · exact other (y := .coin a d) (y' := .coin a d) nofun (by delta Engine.Rest.face Engine.Rest.Reply; delta Engine.Rest.Reply.match_1; rfl) .rfl
  · exact other (y := .pass k v) (y' := .pass k v) nofun (by delta Engine.Rest.face Engine.Rest.Reply; delta Engine.Rest.Reply.match_1; rfl) .rfl
  · exact other (y := .reply k r h o) (y' := .reply k r h o) nofun (by delta Engine.Rest.face Engine.Rest.Reply; delta Engine.Rest.Reply.match_1; rfl) .rfl
  · exact other (y := .look) (y' := .look) nofun (by delta Engine.Rest.face Engine.Rest.Reply; delta Engine.Rest.Reply.match_1; rfl) .rfl
open Many in
theorem stronger : Stronger := fun Q Z C R n A => by
  rw [Joined.forgery, forgery, play_eq (Joined.after Q Z C R) _ _ rfl (win := fun a w => (model Q).unanswered 4 a w.1.1) fun _ _ => rfl,
    play_eq (after Q Z C R) _ _ rfl (win := fun a w => (model Q).unreleased 4 a w.1.1) fun _ _ => rfl]
  refine Prog.Le.pr _ (Released.half_le ((Half.refl _).bind fun s _ e => e ▸ ?_))
  show Half _ (Prog.serve (real s n) _ _ >>= _) (Prog.serve (lateReal s n) _ _ >>= _)
  dsimp only
  erw [serve_map, serve_serve_pair, Functor.map_map, bind_map_left]
  refine Half.bind (half_serve (Rel := Both) (L := fun _ => false) (fun y t u _ e => move_half s y t u e) _ (Prog.Calls.none _ 0) ?_) ?_
  · exact ⟨rfl, rfl, rfl, ⟨(), C.toList.map .corrupt⟩, rfl, fun _ => ⟨nofun, nofun⟩, fun _ _ => nofun, fun _ _ _ q => by simp [Log.Noted] at q,
      fun _ _ _ _ q => by simp [Log.Started] at q, ⟨rfl, rfl, rfl, ⟨rfl, rfl⟩, fun _ _ => rfl⟩, fun _ _ _ q => by simp [Log.Noted] at q⟩
  rintro ⟨a, _, ⟨c, _⟩, _⟩ ⟨_, _, _, ⟨_, _⟩, _⟩ ⟨⟨⟩, -, -, -, w, e, I⟩
  cases e
  have b : Bear (model Q) (model Q) := ⟨rfl, rfl⟩
  refine ((Half.refl _).map (U := fun u v => u → v) fun _ _ e u => ⟨e ▸ u.1, I.near.protects b u.2⟩).map fun _ _ e u =>
    ⟨e u.1, fun y h l ⟨r, p, en, all, _⟩ => ?_⟩
  have up {j} (q : w.Released y j r) : c.log.Answered j r := let ⟨i, e, n, s, q⟩ := q; ⟨[], i, e, n, I.near.twin.2 ▸ s, I.late _ _ _ q⟩
  refine u.2 h (I.near.symm.line b l) ⟨r, p, ?_, fun j m hon => up (all j m (I.near.honest b ▸ hon)), fun _ j _ ⟨_, i, e, n, s, q⟩ => ⟨?_, nofun⟩⟩
  · rw [I.near.enough b]
    exact en.trans (card_le_card fun j m => mem_filter.2 ⟨(mem_filter.1 m).1, (mem_filter.1 m).2.imp_left up⟩)
  · obtain ⟨r', s', m⟩ := I.signer _ _ _ q
    cases I.one _ _ _ _ s s'
    exact e ▸ m
end MoulinUnaided.Joined.Late
