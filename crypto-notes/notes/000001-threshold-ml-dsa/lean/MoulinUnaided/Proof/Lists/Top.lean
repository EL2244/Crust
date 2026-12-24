import MoulinUnaided.Proof.Lists.Declared
import MoulinUnaided.Proof.Many.Last
import MoulinUnaided.Proof.Quantum.Lift
/-! # From requests with lists to the core -/
noncomputable section
namespace MoulinUnaided.Lists
open Common Common.Threshold Common.Channels Moulin Classical Function Many Finset
open IdealSigner (Oracle)
variable {Q : Caps} {bad : ℕ → Prop} {w : Config (lists Q)} {u : Seen Q} {r : Config (scheme Q)} {C : Finset ℕ} {α : Type}

theorem party' {l : Log (lists Q)} {c : ℕ} {P : ℕ → Prop} : l.Party c P ↔ P c := ⟨fun ⟨_, a, p⟩ => a ▸ p, fun p => ⟨c, rfl, p⟩⟩
def lift (c : Committee τ) : Committee τ' := ⟨c.T, c.parties, c.label⟩
def raise (h : Holding τ) : Holding τ' := ⟨h.key, lift h.com⟩
section
variable (H : Tie bad w u r)
include H
theorem Tie.enough {h} {P P' : ℕ → Prop} (p : ∀ c, P c → P' c) (e : (model Q).Enough r.log h P) : (model' Q).Enough w.log (raise h) P' :=
  le_trans e (card_le_card fun c a => by
    rw [@mem_filter _ _ (_)] at a ⊢
    refine ⟨a.1, a.2.imp (p c) ?_⟩
    simp only [Model.Honest, party₁, party', H.rcorrupt, H.corrupt, model, model', capped, Model.static, false_and]; exact id)
theorem Tie.moved {j k h c aux} (a : r.log.Started j k (.reshare h c aux)) :
    ∃ n, k = run n none ∧ w.log.Started j n (.reshare (raise h) (lift c) (.inl aux)) := by
  obtain ⟨n, ⟨e, c', st, p⟩ | ⟨_, _, _, _, _, _, -, -, p, -⟩⟩ := H.started _ _ _ a
  · unfold plain at p; split at p <;> cases p; exact ⟨n, e, st⟩
  · cases p
theorem Tie.line {h₀ h} (a : (model Q).Line r.log true h₀ h) : (model' Q).Line w.log true (raise h₀) (raise h) := by
  induction a with
  | first => exact .first
  | next _ a c p ih =>
    obtain ⟨aux, a⟩ := a
    obtain ⟨k, aux', st, nt⟩ := party₁.1 p
    obtain ⟨n, rfl, st'⟩ := H.moved st
    exact .next ih ⟨.inl aux, H.enough (fun c b => let ⟨_, b⟩ := party₁.1 b; let ⟨n, _, b⟩ := H.moved b; party'.2 ⟨n, b⟩) a⟩ c
      (party'.2 ⟨n, _, st', (H.keys ..).2 nt⟩)
theorem Tie.unread {f : Forgery τ'} (b : w.log.Born f.origin) (new : (model' Q).New w.log w.log.Answered true 4 f) :
    Unread ⟨hold f.origin, f.msg, f.sig⟩ (complete u) r := by
  refine ⟨?_, fun sid k old h S z N ⟨ρ, S', e₁, e₂, ⟨j₀, m₀⟩, all⟩ nm line fit => ?_⟩
  · obtain ⟨i, m, b⟩ := b.resolve_left id
    obtain ⟨n, aux, st, nt⟩ := party'.1 b
    obtain ⟨c', c, st', p⟩ := H.begun i n (.inr ⟨_, nt⟩)
    cases H.once _ _ _ _ st st'
    cases aux <;> cases p
    exact .inr ⟨i, m, party₁.2 ⟨_, _, H.back _ _ _ _ st rfl, (H.keys ..).1 nt⟩⟩
  rw [H.log, H.corrupt] at m₀ all
  have took (j) (m : j ∈ honest bad S') : S' = ρ.task.S ∧ ∃ n, Took w.log r.shared.1.1.named j n ρ.order ρ.task := by
    have := all j m; rw [H.copy, Option.isSome_map] at this
    obtain ⟨x, this⟩ := Option.isSome_iff_exists.1 this
    exact ⟨(H.joint _ _ _ _ this).1, (H.joint _ _ _ _ this).2.1⟩
  obtain ⟨rfl, -, _, _, _, _, _, -, -, -, nm'⟩ := took j₀ m₀
  dsimp only at e₁ e₂; subst e₁
  have t : ρ.task = .batch old h S z := (Prod.mk.inj (Option.some.inj (nm'.symm.trans nm))).1
  have did (j) (m : j ∈ S) (hon : ¬ bad j) : w.log.Answered j ⟨raise h, S, f.msg, .inr (ρ.order.sid, ρ.order.list)⟩ := by
    obtain ⟨-, n, h', S', _, _, _, st, nt, t', -⟩ := took j (mem_filter.2 ⟨t ▸ m, hon⟩)
    cases t.symm.trans t'; exact ⟨_, party'.2 ⟨n, e₂ ▸ st, nt⟩⟩
  have hon {c} (a : (model' Q).Honest w.log (raise h) c) : ¬ bad c := fun b => a.2 (party'.2 ⟨H.corrupt ▸ b, fun e => e.1⟩)
  refine new _ (H.line line) ⟨⟨raise h, S, f.msg, _⟩, ⟨rfl, rfl⟩, le_trans fit.2 (card_le_card fun c m => ?_), fun c m a => did c m (hon a),
    fun _ c _ ⟨y, a⟩ => ⟨?_, nofun⟩⟩
  · rw [@mem_filter _ _ (_)]; exact ⟨fit.1 m, or_iff_not_imp_right.2 fun a => did c m (hon (not_not.1 a))⟩
  · obtain ⟨n, st, nt⟩ := party'.1 a
    obtain ⟨q, st', m⟩ := H.signer _ _ _ nt
    cases H.once _ _ _ _ st st'; exact m
end
def first (C : Finset ℕ) : Seen Q := ⟨⟨(), C.toList.map .corrupt⟩, fun _ _ => none, ∅, .init _⟩
def seen' (C : Finset ℕ) : Unit × (ℕ → Option State) := ((), fun i => if i ∈ C then some (.init, fun _ => none) else none)
theorem declares_serve (p : Prog (Move (lists Q)) Move.Reply α) (u : Seen Q) :
    Leaves (fun r => complete u ⊆ complete r.2) (p.serve listHost u) ∧ Declares (fun r => complete r.2) (p.serve listHost u) := by
  induction p generalizing u with
  | ret => exact ⟨.rfl, trivial⟩
  | draw d k ih => exact ⟨fun b => (ih b u).1, fun b => (ih b u).2⟩
  | ask x k ih => exact ⟨(grows x u).1.bind fun r a => (ih r.1 r.2).1.mono fun _ b => a.trans b, (grows x u).2.bind fun r => ih r.1 r.2⟩
theorem plays' (A : Adversary (lists Q) α) : Sim (Then (· ∈ C)) ((model' Q).play C A) ((model Q).play C fun _ => (A (seen' C)).serve listHost (first C)) := by
  have e : (model' Q).play C A = .draw Stock.key fun s => (A (seen' C)).serve (model' Q).answer
      ⟨⟨(), C.toList.map .corrupt⟩, fun _ => (.init, fun _ => none), (.empty, s), .init _⟩ := by
    refine congrArg (Prog.draw _) (funext fun k => ?_)
    show Prog.serve _ _ _ = _
    unfold seen'; congr!
  rw [e, scheme_play]
  refine .draw _ fun s => ?_
  rw [Prog.serve_serve]
  refine (Sim.serve (Rel := fun w (z : _ × _) => Tie (· ∈ C) w z.1 z.2) (fun x _ _ _ H => (move' H x).right fun _ _ t => .ret t) _
    (Prog.Calls.none _ 0) ?_).right fun _ _ t => .ret t
  have c {τ O R} {S : Scheme τ O R} {p} {C : Finset τ.Id} : (⟨p, C.toList.map .corrupt⟩ : Log S).Corrupt = (· ∈ C) := funext fun i => by simp [Log.Corrupt]
  exact ⟨rfl, c, c, fun _ => rfl, fun _ => rfl, rfl, ⟨fun _ _ _ => (ite_self _).symm, fun _ _ => rfl, fun _ _ => rfl, rfl, fun _ => rfl, fun _ => rfl⟩,
    rfl, rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ => .rfl, fun _ => ⟨nofun, nofun⟩, fun _ _ => nofun,
    fun _ _ _ h => (h rfl).elim, nofun, fun _ _ _ _ h => (h rfl).elim, nofun, nofun, by simp [Log.Started], by simp [Log.Started],
    by simp [Log.Noted], by simp [listed, Log.Started], by simp [Log.Started], by simp [Log.Noted], by simp [Log.Noted, Machine.init]⟩
theorem sameView : SameView := fun Q C _ A P => by
  refine Sim.pr ((plays' (C := C) A).bind ?_) _
  rintro ⟨a, w⟩ ⟨⟨_, u⟩, r⟩ ⟨rfl, -⟩
  exact .ret rfl
theorem toCore_holds : ToCore := fun Q C A hQ => by
  refine le_trans (Prog.Le.pr _ ((plays' A).1 _ _ ?_)) (unread_core C hQ (fun _ => (A (seen' C)).serve listHost (first C))
    (fun r => ⟨hold r.1.origin, r.1.msg, r.1.sig⟩) (fun r => complete r.2) fun _ => (declares_serve ..).2)
  rintro ⟨f, w⟩ ⟨⟨_, u⟩, r⟩ ⟨rfl, H⟩
  simp only [Model.unanswered, Model.forged, Model.valid, unread, Prog.bind_eq, Prog.pure_eq, Prog.map_eq, Prog.bind_assoc, Prog.bind_ret_left]
  exact .bind fun _ => .bind fun _ => .ret fun h => ⟨h.1.1, H.unread h.1.2.1 h.2⟩
set_option exponentiation.threshold 600 in
theorem secure_of (ideal : IdealSigner.Classical) : Secure := by
  intro Q C A α n M h1 range hn hM cap
  have calls (i) : Law.Calls Move.isOracle (unlist C A i) (n + M) := by
    refine law_map _ (law_mono (law_serve (k := 1) (k' := 1) (fun x s => ?_) (hn _) (hM _) _) (by omega))
    rw [ite_self]; exact (cheap Q).oracles x s
  obtain ⟨c, s⟩ := counted Q C (unlist C A) _ _ calls fun i => law_map _ ((cheap Q).sends (hM _) _)
  obtain ⟨f, l, m⟩ := ideal Q.signer α _ _ _ range c s (by omega)
  have e : ((1 : ℕ) : ℝ) * ((n + M + 462 * (64 * M) : ℕ) : ℝ) + ((64 * (96 * (64 * M) + 2) : ℕ) : ℝ) = hashed (n + M) (64 * M) := by
    unfold hashed; push_cast; ring
  simp only [Gains.counted, e, mul_one_div] at f m
  have o := (toCore_holds Q C A h1).trans (Core.simulated Q _)
  unfold Caps.extra reduction
  simp only [Caps.signer] at f l m o ⊢
  exact ⟨by linarith, by linarith⟩
end MoulinUnaided.Lists
