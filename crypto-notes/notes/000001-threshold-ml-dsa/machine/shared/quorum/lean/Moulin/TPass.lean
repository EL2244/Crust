import Moulin.TDef
import Moulin.JStepA
import Moulin.JCoinsA
/-! Commands that the clock of the model hands on unchanged. -/
namespace Threshold.Moulin
open Skel E2E E2E.RO Fields MM Spec Classical
noncomputable section

/-- The state of the clock after the command q with the answer a. -/
def obs (C : RO.Clock) (c : CSt) (q : RCmd K) (a : RAns K) : CSt :=
  match q with
  | .task p hd _ _ seed => match a with
    | .hello .. => c.drew p (p, hd.byte, decide (hd.kind = .reshare ∧ p.1 = hd.newDesc), c.now / C.per, seed)
    | _ => c
  | .copy h => c.image h
  | q => match q.target with
    | some h => match c.procs[h]? with | some X => c.took h X | none => c
    | none => c
def Timely (C : RO.Clock) (c : CSt) (q : RCmd K) : Prop :=
  (∀ p hd nm per sd, q = .task p hd nm per sd → per = c.now / C.per) ∧
    ∀ h, q.target = some h → ∃ X, c.procs[h]? = some X ∧ c.now < X.born + C.life
def Thru {α : Type} (C : RO.Clock) (p : α → CSt → Prop) : RC α → CSt → Prop
  | .ret x, c => p x c
  | .ask q k, c => Timely C c q ∧ ∀ a, Thru C p (k a) (obs C c q a)
  | .coin _ k, c => ∀ b, Thru C p (k b) c
/-- Commands that the clock does not read. -/
def Aside : RCmd K → Prop
  | .hash _ | .ro _ | .ek _ | .setEk .. | .okRun .. | .hear .. => True
  | _ => False
def Easy : RCmd K → Prop
  | .hash _ | .ro _ | .okRun .. | .task .. => True
  | _ => False

variable {C : RO.Clock} {c : CSt} {α β : Type}
theorem clk_base {q : RCmd K} (h : Timely C c q) : clk C c (.base q) = .ask q fun a => .ret (a, obs C c q a) := by
  have tg : ∀ n, q.target = some n → (match c.procs[n]? with
      | none => .ret (.quiet, c)
      | some X => if X.born + C.life ≤ c.now then .ask (.drop n) fun _ => .ret (.quiet, c) else .ask q fun a => .ret (a, c.took n X) :
        Prog (RCmd K) (RAns K) (RAns K × CSt)) = .ask q fun a => .ret (a, match c.procs[n]? with | some X => c.took n X | none => c) := fun n e => by
    obtain ⟨X, a, b⟩ := h.2 n e
    simp only [a, if_neg (Nat.not_le.2 b)]
  cases q with
  | task p hd nm per sd =>
    rw [h.1 _ _ _ _ _ rfl]
    simp only [clk, obs]
    congr 1; funext a; cases a <;> rfl
  | first | reply | handed | fin | request | «unseal» | phase | check | free => exact tg _ rfl
  | _ => rfl
theorem Thru.mono {p p' : α → CSt → Prop} (h : ∀ x c, p x c → p' x c) {T : RC α} : ∀ {c}, Thru C p T c → Thru C p' T c := by
  induction T with
  | ret x => exact h x _
  | ask q k ih => exact fun a => ⟨a.1, fun x => ih x (a.2 x)⟩
  | coin d k ih => exact fun a x => ih x (a x)
theorem Thru.bind {p : β → CSt → Prop} {f : α → RC β} {T : RC α} : ∀ {c}, Thru C (fun x c => Thru C p (f x) c) T c → Thru C p (T.bind f) c := by
  induction T with
  | ret x => exact id
  | ask q k ih => exact fun a => ⟨a.1, fun x => ih x (a.2 x)⟩
  | coin d k ih => exact fun a x => ih x (a x)
theorem Thru.map {p : β → CSt → Prop} {f : α → β} {T : RC α} (h : Thru C (fun x c => p (f x) c) T c) : Thru C p (T.map f) c := Thru.bind h
theorem aside_fine {q : RCmd K} (h : Aside q) : Timely C c q ∧ ∀ a, obs C c q a = c := by
  cases q <;> first | exact h.elim | exact ⟨⟨nofun, nofun⟩, fun _ => rfl⟩
theorem thru_aside {p : α → CSt → Prop} {T : RC α} (h : Asks Aside T) (hp : ∀ x, p x c) : Thru C p T c := by
  induction T with
  | ret x => exact hp x
  | ask q k ih => exact ⟨(aside_fine h.1).1, fun a => by rw [(aside_fine h.1).2]; exact ih a (h.2 a)⟩
  | coin d k ih => exact fun b => ih b (h b)
theorem askR_only {p : RCmd K → Prop} (h1 : ∀ x, p (.hash x)) (h2 : ∀ x, p (.ro x)) (E : Env) (pad : Orc.Pad) (z : XQ) : Asks p (askR E pad z) := by
  unfold askR
  cases Orc.answer id E pad z with
  | inl y => trivial
  | inr z =>
    dsimp only [Sum.elim]
    split
    · exact ⟨h1 _, fun x => by dsimp only; split; trivial; exact LazyTools.asks_fail _⟩
    · exact ⟨h2 _, fun x => by dsimp only; split; trivial; exact LazyTools.asks_fail _⟩
    · exact LazyTools.asks_fail _
theorem askH_only {p : RCmd K → Prop} (h : ∀ x, p (.hash x)) (x : Bytes) : Asks p (askH x) :=
  ⟨h _, fun x => by dsimp only; split; trivial; exact LazyTools.asks_fail _⟩
theorem onto_aside (E : Env) (pad : Orc.Pad) (T : Orc α) : Asks Aside (onto (askR E pad) T) :=
  Blk.asks_onto _ (askR_only (fun _ => trivial) (fun _ => trivial) E pad) T
theorem onto_easy (E : Env) (pad : Orc.Pad) (T : Orc α) : Asks Easy (onto (askR E pad) T) :=
  Blk.asks_onto _ (askR_only (fun _ => trivial) (fun _ => trivial) E pad) T

theorem rets_via {Q A Q' A' τ : Type} {O : Q' → A'} {st : τ → Q → Prog Q' A' (A × τ)} {p : α → Prop} {T : Prog Q A α} (h : LazyTools.Rets p T) :
    ∀ {s x s'}, Gives O (T.via st s) (x, s') → p x := by
  induction T with
  | ret y => intro s x s' g; cases g; exact h
  | ask q k ih => intro s x s' g; obtain ⟨r, -, g⟩ := Gives.bind_iff.1 g; exact ih r.1 (h r.1) g
  | coin d k ih => exact fun g => g.elim
variable {L : Lim} {U : Setup} {E : Env} {Ω : Pt → Big}
attribute [local irreducible] rhello in
theorem easy_len {q : RCmd K} (h : Easy q) {t : RWorld K} (e : c.procs.length = t.procs.length) :
    LazyTools.Rets (fun r => (obs C c q r.1).procs.length = r.2.procs.length) (rctrl U L.cap E L.n false t q) := by
  cases q with
  | hash x => exact LazyTools.rets_map _ fun _ => e
  | ro x => exact LazyTools.rets_map _ fun _ => e
  | okRun p a => exact e
  | task p hd nm per sd =>
    have go : ∀ s : RWorld K, s.procs = t.procs → LazyTools.Rets (fun r => (obs C c (.task p hd nm per sd) r.1).procs.length = r.2.procs.length)
        (rhello U s p hd nm per sd) := fun s x => by
      unfold rhello
      refine LazyTools.rets_bind _ fun _ => LazyTools.rets_bind _ fun _ => LazyTools.rets_bind _ fun _ => LazyTools.rets_bind _ fun _ =>
        LazyTools.rets_bind _ fun _ => LazyTools.rets_map _ fun _ => ?_
      simp only [obs, CSt.drew, List.length_append, List.length_cons, List.length_nil, x, e]
    show LazyTools.Rets _ (rstep U L.cap E L.n false t (.task p hd nm per sd))
    simp only [rstep]
    generalize (if hd.kind = Kind.reshare ∧ p.1 = hd.newDesc then newId p.2 else oldId p.2) = i
    split
    · exact e
    split
    · exact LazyTools.rets_fail _
    split
    · exact go t rfl
    split
    · exact go _ rfl
    · exact e
  | _ => exact h.elim
theorem play_inv {q : RCmd K} {k : RAns K → RC α} {t b r} (h : Gives Ω (playR codec L U E (.ask q k) t b) r) :
    ∃ a t' b', Gives Ω ((rctrl U L.cap E L.n false t q).via (boxP codec L.k L.r) b) ((a, t'), b') ∧ Gives Ω (playR codec L U E (k a) t' b') r := by
  unfold playR at h ⊢
  rw [Prog.via, via_bind'] at h
  obtain ⟨x, a, b⟩ := Gives.bind_iff.1 h
  exact ⟨x.1.1, x.1.2, x.2, a, b⟩
attribute [local irreducible] rctrl in
theorem pass {p : α → CSt → Prop} {T : RC α} : ∀ {c t b x t' b'}, Thru C p T c → Gives Ω (playR codec L U E T t b) ((x, t'), b') →
    ∃ c', Gives Ω (playR codec L U E ((below T).via (clk C) c) t b) (((x, c'), t'), b') ∧ p x c' ∧
      (Asks Easy T → c.procs.length = t.procs.length → c'.procs.length = t'.procs.length) := by
  induction T with
  | ret y => intro c t b x t' b' h g; cases g; exact ⟨c, rfl, h, fun _ e => e⟩
  | ask q k ih =>
    intro c t b x t' b' h g
    obtain ⟨a, t₁, b₁, g1, g2⟩ := play_inv g
    obtain ⟨c', k1, k2, k3⟩ := ih a (h.2 a) g2
    refine ⟨c', ?_, k2, fun z e => k3 (z.2 a) (rets_via (easy_len z.1 e) g1)⟩
    simp only [below, Prog.via, clk_base h.1, Prog.bind]
    exact st_play_ask g1 k1
  | coin d k ih => exact fun _ g => g.elim
end
end Threshold.Moulin
