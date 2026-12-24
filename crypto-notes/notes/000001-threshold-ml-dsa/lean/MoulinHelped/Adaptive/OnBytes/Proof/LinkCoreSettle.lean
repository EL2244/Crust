-- Counterpart under static corruption: `MoulinHelped.Proof.LinkCoreSettle`.
import Shared.Games.Base.Mean
import MoulinHelped.Adaptive.OnBytes.Proof.LinkShape
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Core
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Common.Hop (leaves_bind leaves_map leaves_true)
variable {G : Setup} {O Q α β γ Z : Type} {R : Q → Type} {V : Z → Type}

theorem of_leaves (g : (z : Z) → V z) {P : α → Prop} {p : Prog Z V α} (h : Leaves P p) : ∀ r ∈ (fixed g p).support, P r := by
  induction p with
  | ret a => intro r hr; rw [fixed, PMF.mem_support_pure_iff] at hr; exact hr ▸ h
  | draw q k ih => intro r hr; rw [fixed, PMF.mem_support_bind_iff] at hr; obtain ⟨b, -, hb⟩ := hr; exact ih b (h b) r hb
  | ask z k ih => exact ih _ (h _)
theorem leaves_mono {P P' : α → Prop} {p : Prog Z V α} (h : Leaves P p) (u : ∀ a, P a → P' a) : Leaves P' p := by
  induction p with
  | ret a => exact u a h
  | draw q k ih => exact fun b => ih b (h b)
  | ask z k ih => exact fun v => ih v (h v)
theorem leaves_map' {P : α → Prop} {P' : β → Prop} {p : Prog Z V α} {f : α → β} (h : Leaves P p) (u : ∀ a, P a → P' (f a)) :
    Leaves P' (f <$> p) := leaves_bind h u
theorem leaves_each {n : ℕ} {P : Fin n → α → Prop} {f : Fin n → Prog Z V α} (h : ∀ i, Leaves (P i) (f i)) :
    Leaves (fun v => ∀ i, P i (v i)) (each n f) := by
  induction n with
  | zero => exact fun i => i.elim0
  | succ n ih => exact leaves_bind (h 0) fun a ha => leaves_bind (ih fun i => h i.succ) fun v hv => fun i => Fin.cases ha hv i
theorem leaves_elim (o : Option α) (f : α → Prog Z V (Option β)) : Leaves (fun v => v ≠ none → o ≠ none) (o.elim (pure none) f) := by
  cases o with
  | none => exact fun h => (h rfl).elim
  | some x => exact leaves_mono (leaves_true (f x)) fun _ _ _ => by simp

variable {ok ok' : List (Broadcast G) → ℕ → Outgoing G O → Prop} {call call' : Q → Prop} {ans : (x : Q) → R x → Prop}
theorem follows_mono {fin fin' : List (Broadcast G) → β → Prop} {p : PartySteps G O Q R β} {base : List (Broadcast G)}
    (h1 : ∀ now live m, base.length ≤ now.length → ok now live m → ok' now live m) (h2 : ∀ x, call x → call' x)
    (h3 : ∀ now b, fin now b → fin' now b) : ∀ past live, base.length ≤ past.length → Follows ok call ans fin p past live →
    Follows ok' call' ans fin' p past live := by
  induction p with
  | done b => exact fun _ _ _ h => h3 _ _ h
  | fail => exact fun _ _ _ _ => trivial
  | send m k ih => exact fun past live l h => ⟨h1 _ _ _ l h.1, fun r x => ih r x _ _ (by simp; omega) (h.2 r x)⟩
  | ask x k ih => exact fun past live l h => ⟨h2 _ h.1, fun y a => ih y _ _ l (h.2 y a)⟩
theorem follows_map {fin : List (Broadcast G) → β → Prop} {fin' : List (Broadcast G) → γ → Prop} {p : PartySteps G O Q R β} (f : β → γ)
    (h3 : ∀ now b, fin now b → fin' now (f b)) : ∀ past live, Follows ok call ans fin p past live →
    Follows ok call ans fin' (f <$> p) past live := by
  induction p with
  | done b => exact fun _ _ h => h3 _ _ h
  | fail => exact fun _ _ _ => trivial
  | send m k ih => exact fun past live h => ⟨h.1, fun r x => ih r x _ _ (h.2 r x)⟩
  | ask x k ih => exact fun past live h => ⟨h.1, fun y a => ih y _ _ (h.2 y a)⟩

abbrev hooks [Bad] (wide : Bool → X Vals) : Hooks G X := ⟨id, wide, fun _ _ => pure, State.padded⟩
theorem serve_spec (s : State G) (a : OnlineRun G) (x : Ask) : Leaves (fun r => r.2.runs = s.runs ∧ (r.2.tags = s.tags ∧ r.2.fast = s.fast) ∧ Picks x r.1 ∧
    (r.2.stored = s.stored ∨ ∃ key share y, x = .store key share ∧ r.2.stored.head? = some y ∧ y.2.1 = key)) (s.serve a x) := by
  cases x with
  | offsets r A mu wt =>
    have e : Leaves (fun v : Fin 32 → Option Pick => ∀ τ : Fin 32, v τ ≠ none → wt τ ≠ none)
        (each 32 fun τ : Fin 32 => (wt τ).elim (pure none) (pickOffset r hash A mu) : X _) :=
      leaves_each (P := fun τ (v : Option Pick) => v ≠ none → wt τ ≠ none) fun τ => leaves_elim (wt τ) _
    rw [State.serve]
    refine leaves_map' e fun v hv => ⟨rfl, ⟨rfl, rfl⟩, fun τ h => ?_, .inl rfl⟩
    by_cases c : τ < 32
    · exact ⟨c, hv ⟨τ, c⟩ (by simpa [c] using h)⟩
    · simp [c] at h
  | store key share => exact ⟨rfl, ⟨rfl, rfl⟩, trivial, .inr ⟨_, _, _, rfl, rfl, rfl⟩⟩
  | report key => exact ⟨rfl, ⟨rfl, rfl⟩, trivial, .inl rfl⟩
  | _ => exact leaves_map _ fun _ => ⟨rfl, ⟨rfl, rfl⟩, trivial, .inl rfl⟩
variable (ok : List (Broadcast G) → ℕ → Outgoing G OutputShares → Prop) (P : KeyInfo → Prop) (fin : List (Broadcast G) → Option ReadyBatch → Prop)
structure Settled (c : ℕ) (a : OnlineRun G) (past : List (Broadcast G)) (live : ℕ) (s : State G) (y : Response G) (s' : State G) : Prop where
  tags : s.tags ⊆ s'.tags
  length : s'.runs.length = s.runs.length
  other : ∀ e, e ≠ c → s'.runs[e]? = s.runs[e]?
  recs : s'.stored = s.stored ∨ ∃ x ∈ s'.stored.head?, P x.2.1
  side : s'.fast = s.fast
  run : ∃ a' ∈ s'.runs[c]?, a'.party = a.party ∧ a'.transcript = a.transcript ∧ a'.own.2 .seedCoin = a.own.2 .seedCoin ∧
    ((∀ b, y = .sent b → (∃ p, a'.result = some (some p)) ∧ ∃ b, fin past b ∧ b.isSome) ∧
        (∀ p, a'.result = some (some p) → a.result = some (some p) ∨ ∃ b, fin past b ∧ b.isSome) ∨
      ∃ m f, y = .sent (m.body a.own.2) ∧ a'.wait = some f ∧ a'.log.head? = some (m, m.body a.own.2) ∧ (a'.result = a.result ∧ a'.own = a.own) ∧
        Follows ok (Stores P) Picks fin (.send m f) past live ∧ (a.party ∈ m.echo → (a.party, a.transcript, (m.body a.own.2).entry) ∈ s'.tags))
variable {ok P fin}
theorem settle_spec [Bad] (wide : Bool → X Vals) {c : ℕ} {a : OnlineRun G} {past live} (p : PostCommit G (Option ReadyBatch)) : ∀ s : State G,
    s.runs[c]? = some a → Follows ok (Stores P) Picks fin p past live →
    Leaves (fun r => Settled ok P fin c a past live s r.1 r.2) (State.settle (hooks wide) c p s) := by
  induction p with
  | done b =>
    intro s h F
    have l := (List.getElem?_eq_some_iff.1 h).1
    refine ⟨fun _ m => m, List.length_modify .., fun e n => List.getElem?_modify_ne _ _ (Ne.symm n), .inl rfl, rfl,
      a.ready b, ?_, rfl, rfl, ?_, .inl ⟨fun x e => ?_, fun p e => .inr ⟨b, F, ?_⟩⟩⟩
    · show (s.runs.modify c _)[c]? = _
      rw [List.getElem?_modify_eq, h]; rfl
    · cases b
      exacts [rfl, update_of_ne (a := Output.seedCoin) (a' := Output.part) (by simp) ..]
    · cases b
      · simp [h, OnlineRun.deposit] at e
      · exact ⟨⟨_, rfl⟩, _, F, rfl⟩
    · cases b
      exacts [(nomatch e), rfl]
  | fail => exact fun s h _ => ⟨fun _ m => m, rfl, fun _ _ => rfl, .inl rfl, rfl, a, h, rfl, rfl, rfl, .inl ⟨nofun, fun _ e => .inl e⟩⟩
  | send m f _ =>
    intro s h F
    have l := (List.getElem?_eq_some_iff.1 h).1
    simp only [State.settle, h, Option.elim, pure_bind, Option.getD_some]
    refine ⟨fun x u => ?_, List.length_set .., fun e n => List.getElem?_set_ne (Ne.symm n), .inl rfl, rfl, _, List.getElem?_set_self l,
      rfl, rfl, rfl, .inr ⟨m, f, rfl, rfl, rfl, ⟨rfl, rfl⟩, F, fun u => ?_⟩⟩
    · show x ∈ (if _ then _ else _); split_ifs
      exacts [List.mem_cons_of_mem _ u, u]
    · show _ ∈ (if _ then _ else _); rw [if_pos u]; exact List.mem_cons_self
  | ask x k ih =>
    intro s h F
    simp only [State.settle, h, Option.elim]
    refine leaves_bind (p := s.serve a x) (serve_spec s a x) fun r u => leaves_mono (ih r.1 r.2 (u.1 ▸ h) (F.2 _ u.2.2.1)) fun r' v => ?_
    refine ⟨u.2.1.1 ▸ v.tags, u.1 ▸ v.length, u.1 ▸ v.other, ?_, v.side.trans u.2.1.2, v.run⟩
    rcases v.recs with e | e
    · rcases u.2.2.2 with e' | ⟨key, share, y, rfl, e', rfl⟩
      exacts [.inl (e.trans e'), .inr ⟨y, e ▸ e', F.1⟩]
    · exact .inr e
end MoulinHelped.Adaptive.OnBytes.Linking.Core
