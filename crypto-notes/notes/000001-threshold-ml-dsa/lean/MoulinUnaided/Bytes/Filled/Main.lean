import MoulinUnaided.Bytes.Filled.Statement
import MoulinUnaided.Bytes.Played
import MoulinUnaided.Proof.EngineWire.Parts
import MoulinUnaided.Refused.Level.Proof
/-! # Eight moves that put the term for collisions at 1 -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.EngineWire.Bytes
open Common Common.Channels Moulin.Engine Classical Function
variable {G : Setup} {F : Face G} {Γ : Suite G} {α β : Type}
attribute [local irreducible] ZMod

/-! ## Programs that follow a script -/
structure Script (σ : Type) {Q : Type} (R : Q → Type) where (Fits : σ → Q → Prop) (after : σ → (x : Q) → R x → σ)
section
variable {Q Q' Z σ τ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {E : Script σ R} {E' : Script σ R'}
/-- Calls of a second family fit where P holds, and they change nothing. -/
def Script.beside (E : Script σ R) (P : σ → Prop) : Script σ (Two R V) :=
  ⟨fun s => Sum.elim (E.Fits s) fun _ => P s, fun s => fun | .inl x, y => E.after s x y | .inr _, _ => s⟩
def Script.Walks (E : Script σ R) : Prog Q R α → σ → (α → σ → Prop) → Prop
  | .ret a, s, S => S a s
  | .draw _ k, s, S => ∀ b, Walks E (k b) s S
  | .ask x k, s, S => E.Fits s x ∧ ∀ y, Walks E (k y) (E.after s x y) S
theorem walks_bind {p : Prog Q R α} {f : α → Prog Q R β} {s S} : E.Walks (p.bind f) s S ↔ E.Walks p s fun a s' => E.Walks (f a) s' S := by
  induction p generalizing s with
  | ret a => rfl
  | draw d k ih => exact forall_congr' fun b => ih b
  | ask x k ih => exact and_congr_right fun _ => forall_congr' fun y => ih y
theorem Script.Walks.mono {p : Prog Q R α} {s S S'} (h : E.Walks p s S) (i : ∀ a s', S a s' → S' a s') : E.Walks p s S' := by
  induction p generalizing s with
  | ret a => exact i a s h
  | draw d k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun y => ih y (h.2 y)⟩
theorem Script.Walks.serve {p : Prog Q R α} {s S} (h : E.Walks p s S) {g : (x : Q) → τ → Prog Q' R' (R x × τ)}
    (i : ∀ x t s, E.Fits s x → E'.Walks (g x t) s fun r s' => s' = E.after s x r.1) (t) : E'.Walks (p.serve g t) s fun r s' => S r.1 s' := by
  induction p generalizing s t with
  | ret a => exact h
  | draw d k ih => exact fun b => ih b (h b) t
  | ask x k ih => exact walks_bind.2 ((i x t s h.1).mono fun r _ e => e ▸ ih r.1 (h.2 r.1) r.2)
theorem Script.Walks.via {p : Prog Q R α} {s S} (h : E.Walks p s S) {g : (x : Q) → Prog Q' R' (R x)}
    (i : ∀ x s, E.Fits s x → E'.Walks (g x) s fun r s' => s' = E.after s x r) : E'.Walks (p.via g) s S := by
  induction p generalizing s with
  | ret a => exact h
  | draw d k ih => exact fun b => ih b (h b)
  | ask x k ih => exact walks_bind.2 ((i x s h.1).mono fun r _ e => e ▸ ih r (h.2 r))
theorem Script.Walks.keeps {p : Prog (Q ⊕ Z) (Two R V) α} {s S} (h : (E.beside fun _ => True).Walks p s S) (ν T) :
    E.Walks (p.serve (keeps ν) T) s fun r s' => S r.1 s' := by
  refine h.serve (fun x T s fits => ?_) T
  rcases x with x | x
  · exact ⟨fits, fun _ => rfl⟩
  · rw [Common.keeps]; split
    exacts [rfl, fun _ => rfl]
theorem Safe.walks {p : Prog (Q ⊕ Z) (Two R V) α} {S} (h : Safe (·.isRight) p S) (s) : (E.beside fun _ => True).Walks p s fun _ s' => s' = s := by
  induction p with
  | ret a => rfl
  | draw d k ih => exact fun b => ih b (h b)
  | ask x k ih => cases x with
    | inl => exact nomatch h.1
    | inr => exact ⟨trivial, fun y => ih y (h.2 y)⟩
end

variable (L : Limits) (i j : Moulin.Engine.Party G) (b : Body G → Body G → Body G)
/-- The number of moves made and the two first messages. -/
abbrev Stage (Γ : Suite G) := ℕ × Option (Message Γ) × Option (Message Γ)
/-- The moves of `filling`, with any hidden cells. -/
def Due (s : Stage Γ) : Move F Γ → Prop
  | .start k t => t = ⟨.make L.first⟩ ∧ (s.1 = 0 ∧ k = i ∨ s.1 = 1 ∧ k = j)
  | .begin c ns => ns = pair i j ∧ s.1 = c + 2 ∧ c < 2
  | .reply c r .. => s.1 = 4 ∧ c = 0 ∧ r = answered i j b 0 s.2.1 s.2.2 ∨ s.1 = 5 ∧ c = 1 ∧ r = answered i j b 1 s.2.1 s.2.2
  | .pass c .. => s.1 = c + 6 ∧ c < 2
  | _ => False
def Stage.next (s : Stage Γ) : (x : Move F Γ) → x.Reply → Stage Γ
  | .begin c _, y => (s.1 + 1, if c = 0 then (y, s.2.2) else (s.2.1, y))
  | _, _ => (s.1 + 1, s.2)
/-- These moves, and then any. -/
def script : Script (Stage Γ) (Move.Reply (F := F) (Γ := Γ)) := ⟨fun s x => s.1 = 8 ∨ Due L i j b s x, fun s x y => if s.1 = 8 then s else s.next x y⟩
abbrev Plays (p : Prog (Move F Γ) Move.Reply α) (s : Stage Γ) : Prop := (script L i j b).Walks p s fun _ s => s.1 = 8
abbrev asks : Script (Stage Γ) (Two (Move.Reply (F := F) (Γ := Γ)) (Small.Ans (Γ := Γ))) := (script L i j b).beside (·.1 = 8)
variable {L i j b}
theorem Script.free {Q σ : Type} {R : Q → Type} {E : Script σ R} {s} (h : ∀ x, E.Fits s x ∧ ∀ y, E.after s x y = s) (p : Prog Q R α) : E.Walks p s fun _ s' => s' = s := by
  induction p with
  | ret a => rfl
  | draw d k ih => exact ih
  | ask x k ih => exact ⟨(h x).1, fun y => ((h x).2 y).symm ▸ ih y⟩
theorem plays_filling (v) : Plays L i j b (filling (F := F) (Γ := Γ) L i j b v) (0, none, none) :=
  ⟨.inr ⟨rfl, .inl ⟨rfl, rfl⟩⟩, fun _ => ⟨.inr ⟨rfl, .inr ⟨rfl, rfl⟩⟩, fun _ => ⟨.inr ⟨rfl, rfl, by decide⟩, fun _ => ⟨.inr ⟨rfl, rfl, by decide⟩, fun _ =>
    ⟨.inr (.inl ⟨rfl, rfl, rfl⟩), fun _ => ⟨.inr (.inr ⟨rfl, rfl, rfl⟩), fun _ => ⟨.inr ⟨rfl, by decide⟩, fun _ => ⟨.inr ⟨rfl, by decide⟩, fun _ => rfl⟩⟩⟩⟩⟩⟩⟩⟩
theorem plays_then (v) (q : Prog (Move F Γ) Move.Reply α) : Plays L i j b (filling L i j b v >>= fun _ => q) (0, none, none) :=
  walks_bind.2 ((plays_filling v).mono fun _ s e => (Script.free (E := script L i j b) (fun _ => ⟨Or.inl e, fun _ => if_pos e⟩) q).mono fun _ _ e' => e' ▸ e)
theorem asks_then (v) (q : Prog (Move F Γ ⊕ Small Γ) (Two Move.Reply Small.Ans) α) :
    (asks L i j b).Walks (((filling L i j b v).via fun y => .ask (.inl y) .ret) >>= fun _ => q) (0, none, none) fun _ s => s.1 = 8 :=
  walks_bind.2 (((plays_filling (L := L) (i := i) (j := j) (b := b) v).via (E' := asks L i j b) (g := fun y => .ask (.inl y) .ret) fun _ _ e => ⟨e, fun _ => rfl⟩).mono fun _ s e =>
    (Script.free (E := asks L i j b) (fun | .inl _ => ⟨Or.inl e, fun _ => if_pos e⟩ | .inr _ => ⟨e, fun _ => rfl⟩) q).mono fun _ _ e' => e' ▸ e)
theorem walks_padding (Φ : Wider Γ) (x : Move F Γ) (k s) (fits : (script L i j b).Fits s x) :
    ((script L i j b).beside fun _ => True).Walks (padding Φ x k) s fun r s' => s' = (script L i j b).after s x r.1 := by
  cases x with
  | reply c r held sum tags =>
    have go (held') (k' : Book Γ) : ((script L i j b).beside fun _ => True).Walks ((·, k') <$> pass (.reply c r held' sum tags) : Padding F Γ _) s
        fun y s' => s' = (script L i j b).after s (.reply (F := F) c r held sum tags) y.1 := ⟨fits, fun _ => rfl⟩
    rw [padding]
    split
    · split_ifs
      · refine walks_bind.2 ((Safe.walks (S := fun _ => True) (safe_map.2 (Safe.mapM _ fun j _ => safe_map.2 ?_)) s).mono fun _ _ e => by subst e; exact go ..)
        split_ifs
        exacts [trivial, ⟨rfl, fun _ => trivial⟩]
      · exact go ..
    · exact go ..
  | _ => exact ⟨fits, fun _ => rfl⟩
theorem plays_drawing (Φ : Wider Γ) {A : Attacker F Γ α} {x s} (h : Plays L i j b (A x) s) : Plays L i j b (drawing Φ A x) s :=
  walks_bind.2 (Script.Walks.keeps (S := fun _ (s : Stage Γ) => s.1 = 8) (walks_bind.2 (h.serve (walks_padding Φ) _)) _ _)
theorem plays_unparted {A : Asker F Γ α} {x s} (h : (asks L i j b).Walks (A x) s fun _ s => s.1 = 8) : Plays L i j b (unparted A x) s := h.via fun
  | .inl _, _, e => ⟨e, fun _ => rfl⟩
  | .inr ⟨.inl _, _⟩, _, e => ⟨.inl e, fun _ => if_pos e⟩
  | .inr ⟨.inr _, _⟩, _, e => ⟨.inl e, fun _ => if_pos e⟩
theorem plays_padded (Φ : Wider Γ) {A : Asker F Γ α} {x s} (one : (asks L i j b).Walks (A x) s fun _ s => s.1 = 8) : Plays L i j b (unparted (drawingParts Φ A) x) s := by
  have two : ((asks L i j b).beside fun _ => True).Walks ((A x).serve (paddingParts Φ) .init) s fun _ s => s.1 = 8 :=
    one.serve (fun | .inl y, k, s, e => (walks_padding Φ y k s e).via (fun | .inl _, _, e => ⟨e, fun _ => rfl⟩ | .inr _, _, _ => ⟨trivial, fun _ => rfl⟩)
                   | .inr _, _, _, e => ⟨e, fun _ => rfl⟩) _
  have three : (asks L i j b).Walks (drawingParts Φ A x) s fun _ s => s.1 = 8 :=
    walks_bind.2 (Script.Walks.keeps (S := fun _ (s : Stage Γ) => s.1 = 8) (walks_bind.2 two) _ _)
  exact plays_unparted three

/-! ## What each move does -/
variable {ρ : Rules G} {s : Crs G} {K : After F α} {W₀ : Moulin.Engine.Party G → Matrix}
/-- Code that calls primitives alone. -/
abbrev Prims (p : Code F Γ β) : Prop := Safe (·.isRight) p fun _ => True
theorem Prims.stay {p : Code F Γ β} (h : Prims p) (z) : Safe (fun _ => True) (p.serve (below ρ s K) z) fun r => r.2.1 = z.1 :=
  (h.serve (I := fun z' => z'.1 = z.1) (fun | .inl _, _, e, _ => nomatch e | .inr _, _, _, e => safe_map.2 ((safe_true _).mono fun _ _ => e)) rfl).mono fun _ e => e.2
theorem Prims.bind {γ : Type} {p : Code F Γ β} {f : β → Code F Γ γ} (h : Prims p) (g : ∀ a, Prims (f a)) : Prims (p >>= f) := safe_bind.2 (h.mono fun a _ => g a)
theorem Prims.ite {c : Prop} [Decidable c] {p q : Code F Γ β} (h : Prims p) (g : Prims q) : Prims (if c then p else q) := by
  split_ifs
  exacts [h, g]
theorem prims_prim (x : Prim Γ) : Prims (prim (F := F) x) := ⟨rfl, fun _ => trivial⟩
theorem prims_pure (a : β) : Prims (pure a : Code F Γ β) := trivial
theorem prims_emit (i d m) : Prims (emit (F := F) (Γ := Γ) i d m) := by
  unfold emit
  rcases m.echo with _ | e
  · trivial
  have k (x : List ℕ) := Prims.bind (Safe.mapM (((d.1.old ∪ d.1.new).erase i).sort (· ≤ ·)) fun j _ => prims_prim (F := F) (Γ := Γ) (.tag e i j d x))
    (f := fun tags => if e = .one ∧ i ∈ d.1.old then ((d.1.new.erase i).sort (· ≤ ·)).mapM (fun j => prim (.encrypt (nameOf d) i j (m.dealing j))) >>=
      fun y => pure (⟨m.body, x, tags, y⟩ : Message Γ) else (pure [] : Code F Γ _) >>= fun y => pure ⟨m.body, x, tags, y⟩)
    fun _ => .ite (Prims.bind (Safe.mapM _ fun j _ => prims_prim _) fun _ => trivial) trivial
  exact .ite (Prims.bind (safe_map.2 (prims_prim _)) k) (k _)
theorem settle_sends (w : World G) (μ : Mode F) (c a) {p : Moulin.Engine.Steps G (Moulin.Engine.Kept G)} (h : ∃ m k, p.run = .ask (.send m) k ∧ m.echo = none) :
    All (w.settle μ c a p) fun r => r.1 ≠ none ∧ ∃ a' : Moulin.Engine.Run G, a'.party = a.party ∧ a'.dg = a.dg ∧ (∃ k, a'.wait = some (none, k)) ∧ r.2.runs = w.runs.set c a' := by
  obtain ⟨m, k, e, n⟩ := h
  unfold World.settle
  refine all_bind.2 ?_
  rw [e]
  exact ⟨nofun, { a with wait := some (m.echo, k), first := if a.dg.2 = [] then m.body.ring else a.first }, rfl, rfl, ⟨k, by rw [← n]⟩, rfl⟩
theorem make_go {j w z} (ok : G.t L.first ≤ (G.on L.first).card) (hj : j ∈ G.on L.first \ G.C) (hc : z.1.1.runs.length < 2) (nb : 2 ≤ ρ.nb) (tries : 2 ≤ L.tries)
    (hR : 2 ≤ G.R) : Safe (fun _ => True) (moved (Γ := Γ) ρ s K L W₀ (.start j ⟨.make L.first⟩) w z)
    fun r => r.1.2.nonces = w.nonces ∧ ∃ a : Moulin.Engine.Run G, a.party = j ∧ a.dg = (⟨.make L.first⟩, []) ∧ (∃ k, a.wait = some (none, k)) ∧ r.2.1.1.runs = z.1.1.runs ++ [a] := by
  have starts : All (parties (F := F) ρ s (.start j ⟨.make L.first⟩ W₀) z.1.1) fun r => r.1 ≠ none ∧ ∃ a : Moulin.Engine.Run G,
      a.party = j ∧ a.dg = (⟨.make L.first⟩, []) ∧ (∃ k, a.wait = some (none, k)) ∧ r.2.runs = z.1.1.runs ++ [a] := by
    refine all_bind.2 ?_
    rw [answer, if_pos ⟨⟨fun _ e => by cases e; exact ok, trivial⟩, by simpa [Moulin.Engine.Task.old, Moulin.Engine.Task.new, Moulin.Engine.Task.to] using hj,
      hc.trans_le nb, fun _ => List.countP_le_length.trans_lt (hc.trans_le hR)⟩]
    refine all_bind.2 ((all_advance _ (Moulin.Engine.Quiet.drawn j)).mono fun y e => ?_)
    rcases y with x | _
    swap; · cases e
    refine (settle_sends _ _ _ _ ?_).mono fun r ⟨h0, a, h1, h2, h3, h4⟩ => ⟨fun c => h0 (Option.map_eq_none_iff.1 c), a, h1, h2, h3, h4.trans (by simp)⟩
    split_ifs
    exacts [⟨_, _, rfl, rfl⟩, ⟨_, _, rfl, rfl⟩, ⟨_, _, rfl, rfl⟩]
  rw [moved, wire]
  show Safe _ (Prog.serve (below ρ s K) (match w.matrices L W₀ ⟨.make L.first⟩ with | some W => _ | _ => _) z) _
  simp only [Desk.matrices, if_true]
  have early : earlier (z.1.1.runs.map fun a => (a.party, a.dg, a.wait.bind (·.1))) < L.tries := List.countP_le_length.trans_lt (by rw [List.length_map]; omega)
  rw [if_pos fun _ => early]
  refine safe_bind.2 ((below_op starts).mono fun r ⟨ne, e⟩ => ?_)
  obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.1 ne
  obtain ⟨y, z'⟩ := r
  cases (hm : y = some m)
  exact ⟨rfl, e⟩
theorem begin_go {c ns w z} {a : Moulin.Engine.Run G} (ha : z.1.1.runs[c]? = some a) (fresh : w.nonces c = none) (own : ns a.party = .inl c)
    (few : ∀ j k, ns j = .inl k → k < z.1.1.runs.length) : Safe (fun _ => True) (moved (Γ := Γ) ρ s K L W₀ (.begin c ns) w z)
    fun r => r.2.1 = z.1 ∧ r.1.2.nonces = update w.nonces c (some ns) ∧ r.1.2.listed = update w.listed c (r.1.1.elim [] (·.listed)) := by
  rw [moved, wire]
  show Safe _ (Prog.serve (below ρ s K) (match (z.1.1.runs.map fun a => (a.party, a.dg, a.wait.bind (·.1)))[c]? with | some (i, d, _) => _ | _ => _) z) _
  simp only [List.getElem?_map, ha, Option.map_some]
  rw [if_pos ⟨fresh, own, by simpa using few⟩, Common.serve_seq]
  exact safe_bind.2 ((Prims.stay (safe_map.2 (Safe.mapM _ fun _ _ => Prims.ite (safe_map.2 (prims_prim _)) (prims_pure _))) z).mono fun r e => ⟨e, rfl, rfl⟩)
theorem reply_go {c y ns x held sum tags w z k} {a : Moulin.Engine.Run G} (ha : z.1.1.runs[c]? = some a) (d : a.dg = (⟨.make L.first⟩, [])) (wait : a.wait = some (none, k))
    (named : w.nonces c = some ns) (old : a.party ∈ G.on L.first) (own : x a.party = w.listed c) (few : (G.on L.first).card ≤ 256) :
    Safe (fun _ => True) (moved (Γ := Γ) ρ s K L W₀ (.reply c ⟨y, ns, x, 0⟩ held sum tags) w z) fun r => r.1.2.nonces = w.nonces ∧ (∀ c' ≠ c, r.1.2.listed c' = w.listed c') ∧
      ∃ a' : Moulin.Engine.Run G, a'.party = a.party ∧ a'.dg = (⟨.make L.first⟩, [⟨y, ns, x, 0⟩]) ∧ r.2.1.1.runs = z.1.1.runs.set c a' := by
  have steps (v u) : All (parties (F := F) ρ s (.step c ⟨y, ns, x, 0⟩ held v u) z.1.1) fun r =>
      ∃ a' : Moulin.Engine.Run G, a'.party = a.party ∧ a'.dg = (⟨.make L.first⟩, [⟨y, ns, x, 0⟩]) ∧ r.2.runs = z.1.1.runs.set c a' := by
    rw [parties]
    simp only [ha, wait]
    exact all_bind.2 ((all_settle ..).mono fun r ⟨a', h1, h2, _, h4, _⟩ => ⟨a', h1, h2.trans (by rw [d]), h4⟩)
  have o : a.party ∈ (⟨.make L.first⟩ : Moulin.Engine.Task G).old := old
  have few' : ((⟨.make L.first⟩ : Moulin.Engine.Task G).old ∪ (⟨.make L.first⟩ : Moulin.Engine.Task G).new).card ≤ 256 := by
    simpa [Moulin.Engine.Task.old, Moulin.Engine.Task.new, Moulin.Engine.Task.to] using few
  rw [moved, wire]
  show Safe _ (Prog.serve (below ρ s K) (match (z.1.1.runs.map fun a => (a.party, a.dg, a.wait.bind (·.1)))[c]? with | some (i, d, e) => _ | _ => _) z) _
  rw [List.getElem?_map, ha]
  dsimp only [Option.map_some]
  rw [named, d, wait]
  dsimp only [Option.bind_some]
  rw [if_pos o, if_pos rfl, show Γ.fill ⟨.make L.first⟩ (bare ⟨y, ns, x, 0⟩) = ⟨y, ns, x, 0⟩ from rfl, if_pos ⟨own, few'⟩, hear, pure_bind]
  dsimp only
  rw [if_neg fun e => nomatch e.1]
  refine safe_bind.2 ((below_op (steps _ _)).mono fun r e => ?_)
  obtain ⟨_ | m, z'⟩ := r
  · exact ⟨rfl, fun _ _ => rfl, e⟩
  · show Safe _ (Prog.serve (below ρ s K) (emit _ _ m >>= _) z') _
    rw [Common.serve_seq]
    exact safe_bind.2 (((prims_emit _ _ m).stay z').mono fun u e' => ⟨rfl, fun _ q => update_of_ne q .., e.imp fun _ e => ⟨e.1, e.2.1, (congrArg (·.1.runs) e').trans e.2.2⟩⟩)

/-! ## The game -/
/-- A property of games that holds if it holds after each path of a first part. -/
def Closed (K : After F α) (Γ : Suite G) (Ψ : Open K Γ Prop → Prop) : Prop :=
  ∀ (β : Type) (p : Open K Γ β) (f : β → Open K Γ Prop), Safe (fun _ => True) p (fun a => Ψ (f a)) → Ψ (p.bind f)
variable (ρ s K L W₀) in
abbrev played (p : Prog (Move F Γ) Move.Reply α) (w : Desk G) (z) := (p.serve (wire L W₀) w).serve (below ρ s K) z
theorem played_ask (x k w z) (fin : _ → Open K Γ Prop) : (played L ρ s K W₀ (.ask x k) w z).bind fin =
    (moved ρ s K L W₀ x w z).bind fun r => (played L ρ s K W₀ (k r.1.1) r.1.2 r.2).bind fin := by
  rw [played, Prog.serve, _root_.Common.Law.serve_bind, _root_.Common.Law.bind_assoc]
theorem Closed.next {Ψ} (c : Closed K Γ Ψ) {p : Prog (Move F Γ) Move.Reply α} {σ w z fin} (h : Plays L i j b p σ) (n : σ.1 ≠ 8)
    (go : ∀ (x : Move F Γ) (k : x.Reply → Prog (Move F Γ) Move.Reply α), Due L i j b σ x → (∀ y, Plays L i j b (k y) (σ.next x y)) →
      Ψ ((moved ρ s K L W₀ x w z).bind fun r => (played L ρ s K W₀ (k r.1.1) r.1.2 r.2).bind fin)) : Ψ ((played L ρ s K W₀ p w z).bind fin) := by
  induction p with
  | ret a => exact absurd h n
  | draw d k ih => exact c _ (.draw d .ret) (fun y => (played L ρ s K W₀ (k y) w z).bind fin) fun y => ih y (h y)
  | ask x k _ => rw [played_ask]; exact go x k (h.1.resolve_left n) fun y => (show (script L i j b).after σ x y = σ.next x y from if_neg n) ▸ h.2 y
/-- Two inputs of the hash with one value serve streams in the table. -/
def Clash (Γ : Suite G) (T : Handle G × Input G (Digest G) (Name G) → Option (Γ.Tag × Moulin.Engine.Dealt)) : Prop := ∃ p : Hashed G × Hashed G,
  (∃ x, T x ≠ none ∧ Γ.Hashes p.1 x.2) ∧ (∃ x, T x ≠ none ∧ Γ.Hashes p.2 x.2) ∧ p.1 ≠ p.2 ∧ Γ.hash p.1 = Γ.hash p.2
def Clashes (D : Open K Γ Prop) : Prop := ∀ T, Safe (fun _ => True) (D.serve (keeps fun _ => unif _) T) fun r => Clash Γ r.2
theorem closed_meets (x) : Closed K Γ (Meets x) := fun _ _ _ h => h.right
theorem closed_clashes : Closed K Γ Clashes := fun _ p f h => by
  induction p with
  | ret => exact h
  | draw d k ih => exact fun T y => ih y (h y) T
  | ask y k ih => exact fun T => safe_bind.2 ((safe_true _).mono fun r _ => ih r.1 (h.2 _) r.2)
theorem due_start {σ} {x : Move F Γ} (h : Due L i j b σ x) : (σ.1 = 0 → x = .start i ⟨.make L.first⟩) ∧ (σ.1 = 1 → x = .start j ⟨.make L.first⟩) := by
  constructor <;> intro e <;> cases x <;> simp only [Due] at h <;> first | omega | skip
  all_goals obtain ⟨rfl, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ := h <;> first | rfl | omega
theorem due_begin {σ c} {x : Move F Γ} (h : Due L i j b σ x) (_ : c < 2) (e : σ.1 = c + 2) : x = .begin c (pair i j) := by
  cases x <;> simp only [Due] at h <;> first | omega | skip
  obtain ⟨rfl, h, -⟩ := h
  rw [Nat.add_right_cancel (h.symm.trans e)]
theorem due_reply {σ} {x : Move F Γ} (h : Due L i j b σ x) : (σ.1 = 4 → ∃ u v w, x = .reply 0 (answered i j b 0 σ.2.1 σ.2.2) u v w) ∧
    (σ.1 = 5 → ∃ u v w, x = .reply 1 (answered i j b 1 σ.2.1 σ.2.2) u v w) := by
  constructor <;> intro e <;> cases x <;> simp only [Due] at h <;> first | omega | skip
  all_goals obtain ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ := h <;> first | omega | exact ⟨_, _, _, rfl⟩
theorem due_pass {σ c} {x : Move F Γ} (h : Due L i j b σ x) (_ : c < 2) (e : σ.1 = c + 6) : ∃ u v, x = .pass c u v := by
  cases x <;> simp only [Due] at h <;> first | omega | skip
  exact ⟨_, _, by rw [Nat.add_right_cancel (h.1.symm.trans e)]⟩
theorem served {i j : Moulin.Engine.Party G} {n y ns x} (oi : i ∈ G.on n) (oj : j ∈ G.on n) : Γ.Hashes (.inl (.inr (Γ.hash (.inl (.inl (⟨.make n⟩, ns))), ⟨y, ns, x, 0⟩)))
    (.inl (.final, i, j, between i j (⟨.make n⟩, [⟨y, ns, x, 0⟩]), [])) := by
  have o : i ∈ (⟨.make n⟩ : Moulin.Engine.Task G).old ∧ j ∈ (⟨.make n⟩ : Moulin.Engine.Task G).old := ⟨oi, oj⟩
  rw [between, if_pos o]
  refine .inl ⟨[⟨y, ns, x, 0⟩], (List.mem_tails ..).2 ?_, rfl⟩
  rw [Suite.marked, if_pos o]
  exact List.suffix_rfl
theorem clashes {p : Prog (Move F Γ) Move.Reply α} {fin} (skips : Skips Γ (⟨.make L.first⟩, pair i j)) (ok : G.t L.first ≤ (G.on L.first).card) (few : (G.on L.first).card ≤ 256)
    (hi : i ∈ G.on L.first \ G.C) (hj : j ∈ G.on L.first \ G.C) (ne : i ≠ j) (nb : 2 ≤ ρ.nb) (tries : 2 ≤ L.tries) (hR : 2 ≤ G.R) (σ) (h : Plays L i j b p (0, none, none)) :
    Clashes ((played L ρ s K W₀ p ⟨fun _ => none, fun _ => {}, fun _ => [], fun _ => none⟩ ((⟨[], [], 0⟩, σ), fun _ _ _ => default, .init _)).bind fin) := by
  have oi := (Finset.mem_sdiff.1 hi).1
  have oj := (Finset.mem_sdiff.1 hj).1
  have pi : pair i j i = .inl 0 := if_pos rfl
  have pj : pair i j j = .inl 1 := (if_neg ne.symm).trans (if_pos rfl)
  have small (k c) (e : pair i j k = .inl c) : c < 2 := by
    unfold pair at e; split_ifs at e <;> cases e <;> decide
  have c : Closed K Γ Clashes := closed_clashes
  have few' : ((⟨.make L.first⟩ : Moulin.Engine.Task G).old ∪ (⟨.make L.first⟩ : Moulin.Engine.Task G).new).card ≤ 256 := by
    simpa [Moulin.Engine.Task.old, Moulin.Engine.Task.new, Moulin.Engine.Task.to] using few
  refine c.next h (show (0 : ℕ) ≠ 8 by decide) fun x k due h => ?_
  obtain rfl := (due_start due).1 rfl
  refine c _ _ _ ((make_go ok hi two_pos nb tries hR).mono fun r ⟨n0, a0, p0, d0, ⟨k0, w0⟩, l0⟩ => c.next (σ := (1, none, none)) (h _) (show (1 : ℕ) ≠ 8 by decide) fun x k due h => ?_)
  obtain rfl := (due_start due).2 rfl
  refine c _ _ _ ((make_go ok hj (by rw [l0]; exact one_lt_two) nb tries hR).mono fun r' ⟨n1, a1, p1, d1, ⟨k1, w1⟩, l1⟩ =>
    c.next (σ := (2, none, none)) (h _) (show (2 : ℕ) ≠ 8 by decide) fun x k due h => ?_)
  replace l1 : r'.2.1.1.runs = [a0, a1] := by rw [l1, l0]; rfl
  replace n1 : r'.1.2.nonces = fun _ => none := n1.trans n0
  obtain rfl := due_begin (c := 0) due (by decide) rfl
  refine c _ _ _ ((begin_go (a := a0) (by rw [l1]; rfl) (by rw [n1]) (p0 ▸ pi) (by rw [l1]; exact small)).mono fun u ⟨l2, n2, x2⟩ =>
    c.next (σ := (3, u.1.1, none)) (h _) (show (3 : ℕ) ≠ 8 by decide) fun x k due h => ?_)
  obtain rfl := due_begin (c := 1) due (by decide) rfl
  refine c _ _ _ ((begin_go (a := a1) (by rw [l2, l1]; rfl) (by rw [n2, n1]; rfl) (p1 ▸ pj) (by rw [l2, l1]; exact small)).mono fun u' ⟨l3, n3, x3⟩ =>
    c.next (σ := (4, u.1.1, u'.1.1)) (h _) (show (4 : ℕ) ≠ 8 by decide) fun x k due h => ?_)
  obtain ⟨held, sum, tags, rfl⟩ := (due_reply due).1 rfl
  refine c _ _ _ ((reply_go (a := a0) (by rw [l3, l2, l1]; rfl) d0 w0 (by rw [n3, n2]; rfl) (p0 ▸ oi) (by rw [p0, x3, x2]; exact if_pos rfl) few).mono
    fun y ⟨n4, x4, b0, q0, e0, l4⟩ => c.next (σ := (5, u.1.1, u'.1.1)) (h _) (show (5 : ℕ) ≠ 8 by decide) fun x k due h => ?_)
  obtain ⟨held', sum', tags', rfl⟩ := (due_reply due).2 rfl
  refine c _ _ _ ((reply_go (a := a1) (by rw [l4, l3, l2, l1]; rfl) d1 w1 (by rw [n4, n3]; rfl) (p1 ▸ oj)
    (by rw [p1, x4 1 one_ne_zero, x3]; exact (if_neg ne.symm).trans (if_pos rfl)) few).mono fun y' ⟨_, _, b1, q1, e1, l5⟩ => ?_)
  replace l5 : y'.2.1.1.runs = [b0, b1] := by rw [l5, l4, l3, l2, l1]; rfl
  replace h : Plays L i j b _ (6, u.1.1, u'.1.1) := h y'.1.1
  let x0 : Input G (Digest G) (Name G) := .inl (.final, j, b0.party, between j b0.party b0.dg, [])
  let x1 : Input G (Digest G) (Name G) := .inl (.final, i, b1.party, between i b1.party b1.dg, [])
  have m0 := (closed_meets (K := K) (Γ := Γ) (.inr (handle x0, x0))).next (ρ := ρ) (s := s) (W₀ := W₀) (w := y'.1.2) (z := y'.2) (fin := fin) h
      (show (6 : ℕ) ≠ 8 by decide) fun x k due h => by
    obtain ⟨v, tags, rfl⟩ := due_pass (c := 0) due (by decide) rfl
    exact .left (pass_meets (a := b0) (by rw [l5]; rfl) (e0 ▸ few') (e0 ▸ hj) (by rw [q0, p0]; exact ne.symm)) _
  have m1 := (closed_meets (K := K) (Γ := Γ) (.inr (handle x1, x1))).next (ρ := ρ) (s := s) (W₀ := W₀) (w := y'.1.2) (z := y'.2) (fin := fin) h
      (show (6 : ℕ) ≠ 8 by decide) fun x k due h => by
    obtain ⟨v, tags, rfl⟩ := due_pass (c := 0) due (by decide) rfl
    refine Safe.right (pass_go.mono fun r ⟨_, l⟩ => (closed_meets _).next (σ := (7, u.1.1, u'.1.1)) (h _) (show (7 : ℕ) ≠ 8 by decide) fun x k due h => ?_)
    obtain ⟨v, tags, rfl⟩ := due_pass (c := 1) due (by decide) rfl
    exact .left (pass_meets (a := b1) (by rw [l, l5]; rfl) (e1 ▸ few') (e1 ▸ hi) (by rw [q1, p1]; exact ne)) _
  refine fun T => ((m0.keeps T).and (m1.keeps T)).mono fun r ⟨t0, t1⟩ => ⟨(.inl (.inr (Γ.hash (.inl (.inl (⟨.make L.first⟩, pair i j))), answered i j b 0 u.1.1 u'.1.1)),
    .inl (.inr (Γ.hash (.inl (.inl (⟨.make L.first⟩, pair i j))), answered i j b 1 u.1.1 u'.1.1))), ⟨_, t0, ?_⟩, ⟨_, t1, ?_⟩, ?_, ?_⟩
  · simp only [x0, e0, q0, p0]; exact served oj oi
  · simp only [x1, e1, q1, p1]; exact served oi oj
  · exact fun e => zero_ne_one (congrFun (congrFun (congrArg (·.body.y) (Prod.mk.inj (Sum.inr.inj (Sum.inl.inj e))).2) i) 0)
  · exact (skips (answered i j b 0 u.1.1 u'.1.1) fun _ _ => 1).symm
theorem clashes_open {A : Attacker F Γ α} (skips : Skips Γ (⟨.make L.first⟩, pair i j)) (ok : G.t L.first ≤ (G.on L.first).card) (few : (G.on L.first).card ≤ 256)
    (hi : i ∈ G.on L.first \ G.C) (hj : j ∈ G.on L.first \ G.C) (ne : i ≠ j) (nb : 2 ≤ ρ.nb) (tries : 2 ≤ L.tries) (hR : 2 ≤ G.R)
    (h : ∀ x, Plays L i j b (A x) (0, none, none)) : Clashes (openGame ρ L K A) := by
  unfold openGame
  generalize (constants : Open K Γ (Crs G)) = q
  refine closed_clashes _ q _ ((safe_true _).mono fun s _ => closed_clashes _ _ _ ((safe_true _).mono fun ⟨y, σ⟩ _ => ?_))
  show Clashes (Prog.bind ((wired L A (y, s)).serve (below ρ s K) _) _)
  rw [wired, Common.serve_map]
  exact (congrArg Clashes (_root_.Common.Law.bind_assoc ..)).mpr (clashes skips ok few hi hj ne nb tries hR σ (h _))
theorem onWhole_one {D D' : Open K Γ Prop} (e : Indistinct D' D) (h : Clashes D) : onWhole K D' = 1 := by
  have full : ∀ r ∈ ((Env.random K.ν).law (D'.serve (keeps fun _ => unif _) fun _ => none)).support, Clash Γ r.2 := by
    rw [show (Env.random K.ν).law (D'.serve (keeps fun _ => unif _) fun _ => none) = (Env.random K.ν).law (D.serve (keeps fun _ => unif _) fun _ => none) from
      ext_mean fun φ => by simp only [Env.mean_law, mean_lawWith_serve, e _ _ _]]
    exact (h _).law _
  unfold onWhole toHash
  generalize D'.serve (keeps fun _ => unif _) (fun _ => none) = p at full ⊢
  refine (collision_bind _ Γ.hash p _).trans (le_antisymm (pr_le_one ..) (le_of_eq_of_le ?_ (Env.pr_mono_map (A := fun _ => True) _ _ fun r m _ => ?_)))
  · rw [Env.Pr, Env.law_map, show (fun _ => True) = const _ True from rfl, PMF.map_const]; simp
  exact (chosen _ (full r m)).2.2
theorem covers {x y c g : ℝ} (hy : y ≤ 1) (hc : c = 1) (hg : 0 ≤ g) : x ≤ x - y + c + g := by linarith
theorem guesses_nonneg (n q) : 0 ≤ guesses Γ n q := by unfold guesses; positivity
attribute [local irreducible] openGame openParts wholeGame toHash toPrf collision guesses Env.Pr in
theorem chance_le {A : Attacker F Γ α} (one : onWhole K (openGame ρ L K A) = 1) (n q) : chance ρ L K A ≤ cost ρ L K A n q := by
  unfold chance cost prfMany
  exact covers (pr_le_one ..) one (guesses_nonneg ..)
attribute [local irreducible] openGame openParts wholeGame toHash toPrf collision guesses Env.Pr in
theorem wholeChance_le {Φ : Wider Γ} {A : Asker F Γ α} (one : onWhole K (openParts ρ L K (drawingParts Φ A)) = 1) (n q) : wholeChance Φ ρ L K A ≤ wholeCost Φ ρ L K A n q := by
  unfold wholeChance wholeCost prfMany
  exact covers (pr_le_one ..) one (guesses_nonneg ..)
attribute [local irreducible] openGame openParts onWhole chance cost wholeChance wholeCost Clashes in
theorem filled : Filled := fun G F Γ α => ⟨fun H e s r y => by rw [e]; rfl, fun ρ L K i j b v =>
  ⟨fun hR => ⟨fun _ => by simp [filling, Prog.Calls], fun _ => by simp [filling, Prog.Calls], hR⟩, fun skips ok few hi hj ne nb tries hR n q => by
    refine ⟨fun A => ?_, fun Φ A => ?_⟩ <;> intro A'
    · have one : onWhole K (openGame ρ L K A') = 1 :=
        onWhole_one (fun _ _ _ => rfl) (clashes_open (A := A') skips ok few hi hj ne nb tries hR fun x => plays_then (b := b) v (A x))
      exact ⟨one, chance_le one n q, fun Φ => onWhole_one (fun _ _ _ => rfl)
        (clashes_open (A := drawing Φ A') skips ok few hi hj ne nb tries hR fun x => plays_drawing Φ (plays_then (b := b) v (A x)))⟩
    · have one : onWhole K (openParts ρ L K (drawingParts Φ A')) = 1 := onWhole_one (actAlike G α F K ρ Γ L _).1
        (clashes_open (A := unparted (drawingParts Φ A')) skips ok few hi hj ne nb tries hR fun x => plays_padded Φ (asks_then (b := b) v (A x)))
      exact ⟨one, wholeChance_le one n q, onWhole_one (actAlike G α F K ρ Γ L _).1
        (clashes_open (A := unparted A') skips ok few hi hj ne nb tries hR fun x => plays_unparted (asks_then (b := b) v (A x)))⟩⟩⟩

/-! ## Under the scheme -/
theorem lifted_calls {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {up : Q → Q'} {down : (y : Q) → R' (up y) → Option (R y)} {o : Q' → Bool} {p : Prog Q R Unit} {n} (a : α)
    (h : p.Calls (o ∘ up) n) : (lifted up down (.ret a) p).Calls o n := by
  induction p generalizing n with
  | ret => trivial
  | draw d k ih => exact fun y => ih y (h y)
  | ask y k ih =>
    refine ⟨h.1, fun r => ?_⟩
    show Prog.Calls o ((down y r).elim _ _) _
    cases down y r
    exacts [trivial, ih _ (h.2 _)]
def NoBase : Move F Γ → Prop | .base _ => False | _ => True
theorem own_filling (v) : Safe NoBase (filling (F := F) (Γ := Γ) L i j b v) fun _ => True := by simp [filling, Safe, NoBase]
section
open Joined Common.Threshold
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R n : ℕ} {Γ : Suite (Z.setup C R)} {i j : Moulin.Engine.Party (Z.setup C R)} {b : Body (Z.setup C R) → Body (Z.setup C R) → Body (Z.setup C R)}
  {f : Functions} {p : Prog (Move (rest Q Z C R).face Γ) Move.Reply Unit} {σ : Stage Γ}
theorem plays_real (h : Plays L i j b p σ) (own : Safe NoBase p fun _ => True) (bad s q t w) : Plays L i j b (Prod.fst <$> (Prod.fst <$>
    (lifted (α := Forgery τ) (fun y => Threshold.Move.ideal (S := Real (JoinedReal.joined Q Γ L n) (suite f)) none (.inl (.engine y))) (fun _ => Option.join) q p).serve
      (Sim.answer (τ := τ) bad 2) t).serve (JoinedReal.lowering Q Γ L n s) w) σ := by
  induction p generalizing σ with
  | ret => exact (Script.free (E := script L i j b) (fun _ => ⟨Or.inl h, fun _ => if_pos h⟩) _).mono fun _ _ e => e ▸ h
  | draw d k ih => exact fun y => ih y (h y) (own y)
  | ask y k ih =>
    show Plays L i j b (Prog.bind (Prog.bind (JoinedReal.lowering Q Γ L n s (.ideal none (.inl (.engine y))) w) _) _) σ
    rw [JoinedReal.lowering, if_pos nofun]
    dsimp only
    rw [if_neg (by cases y <;> first | exact own.1.elim | nofun)]
    exact ⟨h.1, fun a => ih a (h.2 a) (own.2 a)⟩
theorem asks_whole {Φ : Wider Γ} (h : Plays L i j b p σ) (own : Safe NoBase p fun _ => True) (bad s q t w) : (asks L i j b).Walks (Prod.fst <$> (Prod.fst <$>
    (lifted (α := Forgery τ) (fun y => Threshold.Move.ideal (S := Real (JoinedWhole.joined Q Φ L n) (suite f)) none (.inl (.engine (.inl y)))) (fun _ => Option.join) q p).serve
      (Sim.answer (τ := τ) bad 2) t).serve (JoinedWhole.lowering Q Φ L n s) w) σ fun _ s => s.1 = 8 := by
  induction p generalizing σ with
  | ret => exact (Script.free (E := asks L i j b) (fun | .inl _ => ⟨Or.inl h, fun _ => if_pos h⟩ | .inr _ => ⟨h, fun _ => rfl⟩) _).mono fun _ _ e => e ▸ h
  | draw d k ih => exact fun y => ih y (h y) (own y)
  | ask y k ih =>
    show (asks L i j b).Walks (Prog.bind (Prog.bind (JoinedWhole.lowering Q Φ L n s (.ideal none (.inl (.engine (.inl y)))) w) _) _) σ _
    rw [JoinedWhole.lowering, if_pos nofun]
    dsimp only
    rw [if_neg (by cases y <;> first | exact own.1.elim | nofun)]
    exact ⟨h.1, fun a => ih a (h.2 a) (own.2 a)⟩
end
open Joined Active.Level in
attribute [local irreducible] openGame openParts onWhole chance cost wholeChance wholeCost Clashes in
theorem seated : Seated := ⟨met.1, fun Q R Γ n f K b v m q => by
  intro L p skips nb hR
  have card : ((seats.setup taken R).on 0).card = 25 := (by decide +kernel : ((seats.setup taken 0).on 0).card = 25)
  have good (k : Fin seats.n) (h : k.val < 2) : k ∈ (seats.setup taken R).on 0 \ (seats.setup taken R).C := by
    have a : seats.home k = 0 := show k.val / 25 = 0 by omega
    have c : seats.card k ∉ taken := fun m => absurd (show 9 ≤ k.val from (Finset.mem_Icc.1 m).1) (by omega)
    exact Finset.mem_sdiff.2 ⟨by simpa [Setup.on] using a, by simpa using c⟩
  have go {A : Attacker (rest Q seats taken R).face Γ _} (h : ∀ x, Plays L (0 : Fin 50) (1 : Fin 50) b (A x) (0, none, none)) : Clashes (openGame (rules n) L K A) :=
    clashes_open (L := L) skips (card ▸ show 17 ≤ 25 by decide) (card ▸ by decide) (good (0 : Fin 50) two_pos) (good (1 : Fin 50) one_lt_two)
      (show (0 : Fin 50) ≠ 1 by decide) nb (show 2 ≤ 2 ^ 22 by decide) (le_trans (by decide) hR) h
  refine ⟨?_, fun Φ => ?_⟩ <;> intro first <;> refine ⟨fun φ => ⟨fun _ => lifted_calls φ ?_, fun _ => lifted_calls φ ?_, fun _ => lifted_calls φ ?_, fun _ => lifted_calls φ ?_, hR⟩, fun A => ?_⟩
  any_goals (simp [p, filling, Prog.Calls, realMoves, JoinedReal.Want.isMessage, JoinedReal.Want.isHash, JoinedWhole.Want.isMessage, JoinedWhole.Want.isHash]; done)
  · intro B
    have one : onWhole K (openGame (rules n) L K B) = 1 := onWhole_one (fun _ _ _ => rfl) (go fun x => plays_real (plays_filling v) (own_filling v) ..)
    exact ⟨one, chance_le one m q⟩
  · intro B
    have one : onWhole K (openParts (rules n) L K (drawingParts Φ B)) = 1 :=
      onWhole_one (actAlike _ _ _ K _ Γ L _).1 (go (A := unparted (drawingParts Φ B)) fun x => plays_padded Φ (asks_whole (plays_filling v) (own_filling v) ..))
    exact ⟨one, wholeChance_le one m q⟩⟩
end MoulinUnaided.EngineWire.Bytes
