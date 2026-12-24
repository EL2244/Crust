import Gyre.Async.Quantum.Proof.Hashed.FollowAhead
import Gyre.Async.Quantum.Proof.Hashed.FollowName
import Gyre.Async.Quantum.Proof.Hashed.FollowSend
open Gyre.Async.Coupling Gyre.Async.Hashed.Follow.Mir Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Hashed.Follow
open Gyre.Async.Arith Gyre.Async Gyre.Async.Ctx Gyre.Async.Base Gyre.Async.Game Gyre.Async.Rename Gyre.Async.Digests Classical
variable {L : Type} [Field L] [Algebra Fq L] {I : Idx L} {Z : Pairing I} {k : ℕ} {y : Act ℕ (V L) × Way (V L)}
  {pid : ℕ} {x : Proc ℕ (V L)} {b b' : Async.Local ℕ (V L)}

def Twin (Z : Pairing I) (a : Act ℕ (V L)) (pid : ℕ) (x : Proc ℕ (V L)) (b b' : Async.Local ℕ (V L)) : Prop :=
  (¬ Makes b ∧ b' = Z.sh.local x b) ∨ (∃ s n N, b = .deal (.deal s n (keys Z.S.τ s n (positionOf x s)) N) ∧
    b' = .deal (.deal s n (keys Z.τ s n (positionOf x s)) N)) ∨ ∃ s st v, a = .loc pid (.arith (.mulSend s st v)) ∧
    b = .arith (.mulSend s st (s.positions.map fun l => Z.S.ς (s, st, positionOf x s, l))) ∧
    b' = .arith (.mulSend s st ((s.positions.map fun l => Z.S.ς (s, st, positionOf x s, l)).mapIdx fun l w =>
      if Z.sh.μ.hon s (Both.Move.position x s) && Z.sh.μ.hon s (l + 1) then 0 else w))
section
variable {p : Game.Setup L} {τ ς σ} {a' : Act ℕ (V L)}
theorem map_loc {β : Type} {o : Option β} {f : β → Async.Local ℕ (V L)} (h : o.map (fun z => Act.loc pid (f z)) = some a') :
    ∃ b', a' = .loc pid b' := let ⟨_, _, e⟩ := Option.map_eq_some_iff.1 h; ⟨_, e.symm⟩
theorem named_deal {d} (h : named p τ ς σ (.loc pid (.deal d)) = some a') : ∃ b', a' = .loc pid b' := by
  cases d
  case deal => exact map_loc h
  all_goals exact ⟨_, (Option.some.inj h).symm⟩
theorem named_arith {d} (h : named p τ ς σ (.loc pid (.arith d)) = some a') : ∃ b', a' = .loc pid b' := by
  cases d
  case mulSend => exact map_loc h
  all_goals exact ⟨_, (Option.some.inj h).symm⟩
theorem named_kind {a} (h : named p τ ς σ a = some a') :
    (∃ pid b b', a = .loc pid b ∧ a' = .loc pid b') ∨ (∀ pid b, a ≠ .loc pid b) ∧ ∀ pid b, a' ≠ .loc pid b := by
  cases a with
  | loc pid b =>
    refine .inl ⟨pid, b, (?_ : ∃ b', a' = .loc pid b').imp fun _ h => ⟨rfl, h⟩⟩
    cases b
    case deal => exact named_deal h
    case arith => exact named_arith h
    case send =>
      obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 ((named_send (p := p) ..).symm.trans h)
      exact map_loc h
    all_goals exact ⟨_, (Option.some.inj h).symm⟩
  | approve pid t =>
    refine .inr ⟨fun _ _ => nofun, fun _ _ e => ?_⟩
    cases t <;> simp [e, named, Setup.resolve] at h
  | inject pid q m => cases m <;> cases h <;> exact .inr ⟨fun _ _ => nofun, fun _ _ => nofun⟩
  | _ => cases h; exact .inr ⟨fun _ _ => nofun, fun _ _ => nofun⟩
end
theorem capped_open {O : Opn ℕ (V L)} {σ} : Z.S.q.Capped (O.state σ) ↔ Z.S.p.Capped σ := by
  have e : used (O.state σ) = (used σ).map fun y => (y.1, y.2.1, O.pub y.2.2) := by
    simp only [used, Opn.state, List.flatMap_map, List.map_flatMap, Opn.proc, List.filterMap_map, List.map_filterMap]
    refine List.flatMap_congr fun x _ => List.filterMap_congr fun a _ => ?_
    cases a <;> rfl
  show Z.S.p.Capped _ ↔ _
  unfold Setup.Capped
  rw [e, List.filterMap_map, List.filterMap_map, List.flatMap_map]
  refine and_congr (iff_of_eq ?_) (and_congr (iff_of_eq ?_) (iff_of_eq ?_)) <;> congr 4 <;> funext ⟨s, st, y⟩ <;>
    cases st <;> rfl
theorem ite_same {α : Type} {P Q : Prop} {i : Decidable P} {j : Decidable Q} {a b : α} (h : P ↔ Q) :
    (@ite _ P i (some a) none).isSome = (@ite _ Q j (some b) none).isSome := by
  cases i <;> cases j <;> simp_all
theorem other_some {c c' : Ctx Fq (V L) ℕ} (h1 : c'.cor = c.cor) (h2 : c'.committeeOk = c.committeeOk) (h3 : c'.valid = c.valid)
    (T : Sh Fq (V L) ℕ) (σ) {a} (ha : ∀ pid b, a ≠ .loc pid b) : (c'.step .none a (T.state σ)).isSome = (c.step .none a σ).isSome := by
  have e : c'.auth (T.state σ) = c.auth σ := by funext q b; simp only [Ctx.auth, h1]; rfl
  cases a with
  | loc => exact (ha _ _ rfl).elim
  | start => simp only [Ctx.step, h1]; split <;> rfl
  | arrive pid n =>
    simp only [Ctx.step, Mir.running_state, show (T.state σ).net[n]? = σ.net[n]?.map _ from List.getElem?_map ..]
    cases σ.running pid <;> cases σ.net[n]? <;> simp [Mir.party_proc]
    exact ite_same .rfl
  | approve pid t =>
    simp only [Ctx.step, Mir.running_state]
    cases σ.running pid <;> cases t <;> simp [Ctx.mayApprove, h2, apply_ite Option.isSome]
  | _ =>
    simp only [Ctx.step, Mir.running_state, e, h1, h3]
    cases σ.running _ <;> simp [Mir.logs_proc] <;> exact ite_same .rfl
theorem playT_grows {m b σ σ'} (hm : ∀ x ∈ State.procs σ, Member x) (h : playT Z m (.loc pid b) σ = some σ') : size σ < size σ' := by
  rw [playT_loc] at h
  obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 h
  exact size_add hx (act_ne (hm x (Dealing.running_mem hx)) (flags_or b) hr)
abbrev namedS (Z : Pairing I) (k : ℕ) := named Z.S.p Z.τ (Z.S.p.open Z.ω'.ς) (Z.σ' k)
abbrev namedG (Z : Pairing I) (k : ℕ) := named Z.S.p Z.S.τ Z.S.ς (Z.σ k)
variable (B : Z.Base)
include B
theorem named_other (hk : k ≤ Z.n) {a} (ha : ∀ pid b, a ≠ .loc pid b) : namedS Z k a = namedG Z k a := by
  cases a with
  | loc => exact (ha _ _ rfl).elim
  | inject pid q m => cases m <;> simp only [named, shaped_eq B hk] <;> rfl
  | approve pid t => cases t <;> rfl
  | _ => rfl
theorem named_loc (hx : (Z.σ k).running pid = some x) (b₀) : namedG Z k (.loc pid b₀) = none ∧ namedS Z k (.loc pid b₀) = none ∨
    ∃ b b', namedG Z k (.loc pid b₀) = some (.loc pid b) ∧ namedS Z k (.loc pid b₀) = some (.loc pid b') ∧
      Twin Z (.loc pid b₀) pid x b b' := by
  have hx' : (Z.σ' k).running pid = some (Z.sh.proc x) := by rw [Mir.running_state, hx]; rfl
  rcases b₀ with d | d | _ | _ | _ | _ | _ | ⟨s, l, w⟩
  · cases d
    case deal s n ks N => exact .inr ⟨_, _, congrArg (Option.map _) hx, (congrArg (Option.map _) hx').trans (by
      rw [Option.map_some, Mir.positionOf_proc]), .inr (.inl ⟨s, n, N, rfl, rfl⟩)⟩
    all_goals exact .inr ⟨_, _, rfl, rfl, .inl ⟨id, rfl⟩⟩
  · cases d
    case mulSend s st v =>
      refine .inr ⟨_, _, congrArg (Option.map _) hx, (congrArg (Option.map _) hx').trans ?_, .inr (.inr ⟨s, st, v, rfl, rfl, rfl⟩)⟩
      rw [Option.map_some, Mir.positionOf_proc, B.ok.linked.kept.2, B.ok.tabs.2.2.1]
      refine congrArg (fun v => some (Act.loc pid (.arith (.mulSend s st v)))) (List.ext_getElem (by simp) fun n h1 _ => ?_)
      have hn : s.positions[n]'(by simpa using h1) = n + 1 := by simp [Sid.positions, Nat.add_comm]
      simp only [List.getElem_map, List.getElem_mapIdx, hn, Setup.«open», Mir.hon_pair]
      rfl
    all_goals exact .inr ⟨_, _, rfl, rfl, .inl ⟨id, rfl⟩⟩
  case send =>
    simp only [named, named_send, (Basic.running_some.1 hx).1, (Basic.running_some.1 hx').1, Option.bind_some, Mir.sel_proc]
    cases x.mem.findSome? (sel s l w.name) with
    | none => exact .inl ⟨rfl, rfl⟩
    | some z => exact .inr ⟨_, _, rfl, rfl, .inl ⟨id, rfl⟩⟩
  all_goals exact .inr ⟨_, _, rfl, rfl, .inl ⟨id, rfl⟩⟩
theorem twin_ready (h : Z.Acts k y pid x b) (t : Twin Z y.1 pid x b b') (m : Rec L)
    (hf : (∃ s st v, y.1 = .loc pid (.arith (.mulSend s st v))) →
      ∃ g, Coupling.Follows Z.E Z.ω Z.ω' (Z.S.N (Z.σ (k + 1))) (made Z.E Z.ω Z.a (Z.j (k + 1))) m g) :
    let c' := Z.own (Z.σ' k) (Z.circ m (Z.σ' k) (Z.sh.proc x) b')
    (Z.Mirror Z.S.mid c' x (Z.sh.proc x) b b' ∧ (guard c' (Z.sh.proc x) y.2 Z.dig b' ↔ guard Z.S.c x y.2 Z.S.dig b) ∧
      (Changed b' ↔ Changed b)) ∧ ((Changed b → guard Z.S.c x y.2 Z.S.dig b) → Ready Z k m y.2 x b') := by
  intro c'
  have F M a1 a2 := (fitted _ Z B).2 k y pid x b b' (Z.σ' k) m h M a1 a2
    (own_fit B (Mir.le_n h).le (Mir.mem_procs h) (rows_eq B ..) _)
  have fin M a1 a2 (a3 : Changed b' ↔ Changed b) a4 a5 : (Z.Mirror Z.S.mid c' x (Z.sh.proc x) b b' ∧
      (guard c' (Z.sh.proc x) y.2 Z.dig b' ↔ guard Z.S.c x y.2 Z.S.dig b) ∧ (Changed b' ↔ Changed b)) ∧
      ((Changed b → guard Z.S.c x y.2 Z.S.dig b) → Ready Z k m y.2 x b') :=
    ⟨⟨M, (F M a1 a2).1, a3⟩, fun g => ⟨fun e => ⟨(F M a1 a2).1.2 (g (a3.1 e)), (F M a1 a2).2⟩, a4, a5⟩⟩
  rcases t with ⟨hb, rfl⟩ | ⟨s, n, N, rfl, rfl⟩ | ⟨s, st, v, e, rfl, rfl⟩
  · have e : Z.sh.local x b = b ∨ ∃ s l w w', b = .send s l w ∧ Z.sh.local x b = .send s l w' := by
      rcases b with d | d | _ | _ | _ | _ | _ | _ <;> (try cases d) <;>
        first | exact .inl rfl | exact .inr ⟨_, _, _, _, rfl, rfl⟩ | exact (hb trivial).elim
    have M := mirrors _ Z B k y pid x b (Z.σ' k) m h hb
    rcases e with e | ⟨s, l, w, w', rfl, e⟩
    · exact fin M (fun _ _ => by rw [e]) (by rw [e]) (by rw [e]) (fun _ _ _ _ _ _ g => (hb (by rw [← e, g]; trivial)).elim)
        fun _ _ _ _ _ g => (hb (by rw [← e, g]; trivial)).elim
    · exact fin M (fun _ _ => ⟨nofun, nofun⟩) ⟨nofun, nofun⟩ Iff.rfl nofun nofun
  · obtain ⟨M, D⟩ := deal_make B h m
    refine fin M (fun a ha => ⟨fun g => ?_, fun g => ?_⟩) ⟨fun _ => ⟨_, rfl⟩, fun _ => ⟨_, rfl⟩⟩ Iff.rfl
      (fun _ _ _ _ z prev g => ?_) nofun
    · cases g; exact (ha _ _ _ _ rfl).elim
    · cases g; exact (ha _ _ _ _ rfl).elim
    · cases g; exact D z prev
  · obtain ⟨g, hf⟩ := hf ⟨s, st, v, e⟩
    obtain ⟨M, D⟩ := send_make B e h hf
    exact fin M (fun _ _ => ⟨nofun, nofun⟩) ⟨nofun, nofun⟩ Iff.rfl nofun fun _ _ _ z pub g => by cases g; exact D z pub
theorem go_open (hk : k ≤ Z.n) (m : Rec L) (h : ∀ pid b x, namedS Z k y.1 = some (.loc pid b) → (Z.σ k).running pid = some x →
      Ready Z k m y.2 x b) :
    (Z.S.lift (Z.σ k) y.1).bind (goT Z m · (Z.O.state (Z.σ' k))) = (Z.go m (Z.σ' k) y).map Z.O.state ∧
      ∀ a σ, namedS Z k y.1 = some a → playR Z m y.2 a (Z.σ' k) = some σ →
        playT Z m (Z.O.act (Z.σ' k) a) (Z.O.state (Z.σ' k)) = some (Z.O.state σ) := by
  have o a (e : namedS Z k y.1 = some a) := open_step B hk (fitted _ Z B).1 m y.2 a fun pid b x e' => h pid b x (e' ▸ e)
  refine ⟨?_, fun a σ e e' => by rw [o a e, e']; rfl⟩
  have n := name_step B hk y.1 (Z.S.p.open Z.ω'.ς) (playT Z m · (Z.O.state (Z.σ' k)))
    (fun pid b e => by rw [playT_loc, e]; rfl) fun pid q s i n l n' w w' hp => by
      rw [(play_other (by intro _ _ e; cases e) m y.2 _).1, (play_other (by intro _ _ e; cases e) m y.2 _).1]
      exact inject_same ((Digests.pair_iff (p := Z.S.q) rfl).1 hp).1
  have e : ((namedS Z k y.1).bind fun a => playT Z m (Z.O.act (Z.σ' k) a) (Z.O.state (Z.σ' k))) =
      ((namedS Z k y.1).bind (playR Z m y.2 · (Z.σ' k))).map Z.O.state := by
    cases e : namedS Z k y.1 with
    | none => rfl
    | some a => exact o a e
  have f (u : Option (State ℕ (V L))) : (u.map Z.O.state).filter (fun σ => Z.S.q.Capped σ) =
      (u.filter fun σ => Z.S.p.Capped σ).map Z.O.state := by
    cases u with
    | none => rfl
    | some u => simp only [Option.map_some, Option.filter_some, capped_open]; split <;> rfl
  rw [Pairing.go, move, ← f, ← e, ← n]
  cases Z.S.lift (Z.σ k) y.1 <;> rfl
end Gyre.Async.Hashed.Follow
