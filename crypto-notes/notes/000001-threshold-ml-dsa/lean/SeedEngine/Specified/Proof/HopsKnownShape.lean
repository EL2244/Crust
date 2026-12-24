import SeedEngine.Specified.Proof.HopsCore
import SeedEngine.Specified.Proof.HopsKnownTools
/-! The forms in which the hosts over the plain hash answer a basic call. -/
noncomputable section
namespace SeedEngine.Specified.Proof
open Finset Function Classical Common Setting Streaming
set_option linter.unusedSectionVars false

variable {G : Setting} [G.Chosen] {Y : Hashing G} {S : Streaming Y} {α : Type}

section Pure
variable {Q Q' σ β : Type} {R : Q → Type} {R' : Q' → Type} {h : (c : Q) → σ → Prog Q' R' (R c × σ)} {s : σ}

theorem hops_serve_each {n : ℕ} {f : Fin n → Prog Q R β} {v : Fin n → β} (e : ∀ i, (f i).serve h s = pure (v i, s)) :
    (each n f).serve h s = pure (v, s) := by
  induction n with
  | zero => rw [Subsingleton.elim v Fin.elim0]; rfl
  | succ n ih =>
    simp only [each_succ, serve_seq, e, pure_bind, ih fun i => e i.succ, serve_pure]
    exact congrArg (fun v => (pure (v, s) : Prog Q' R' _)) (Fin.cons_self_tail v)

theorem hops_serve_every {n : ℕ} {γ : Fin n → Type} {f : (i : Fin n) → Prog Q R (γ i)} {v : (i : Fin n) → γ i}
    (e : ∀ i, (f i).serve h s = pure (v i, s)) : (Keyed.every n f).serve h s = pure (v, s) := by
  induction n with
  | zero => rw [show v = finZeroElim from funext finZeroElim]; rfl
  | succ n ih =>
    simp only [Keyed.every, serve_seq, e, pure_bind, ih fun i => e i.succ, serve_pure]
    exact congrArg (fun v => (pure (v, s) : Prog Q' R' _)) (Fin.cons_self_tail v)
end Pure

theorem hops_serve_pages (d : G.Dg × G.K.Λ → Fin Y.first.keys → G.Dg) (r : Reach Y.No) (κ : Fin r.keys → G.Dg) (s : Shelf Y) :
    (Y.pages r κ).serve (shelve d) s = pure (fun k p => s.1 (κ k, r.number k p), s) :=
  hops_serve_every fun _ => hops_serve_each fun _ => serve_call ..

/-- The first coin whose keys a call asks. -/
def hopsPoint : HopsCore S → Option (G.Dg × G.K.Λ)
  | .raw (.inr (.first rid o)) => some (rid, o)
  | .typed (.coin rid false o) => some (rid, o)
  | _ => none

/-- The names so far, after a call. -/
def hopsGrow (D : Set G.Dg) : (c : HopsCore S) → c.Ans → Set G.Dg
  | .code (.inl z), a => hopsAdd D z a
  | _, _ => D

theorem HopsRunNamed.ask {c : HopsCore S} {f : c.Ans → HopsRun S α} {D : Set G.Dg} (h : HopsRunNamed (.ask c f) D) :
    (∀ n U, c = .code (.inr (.seed n U)) → n ∈ D) ∧ ∀ a, HopsRunNamed (f a) (hopsGrow D c a) := by
  rcases c with z | z | (z | u) | n | ⟨a, x⟩
  case code.inr => exact ⟨fun n U e => h.1 n U (by cases e; rfl), h.2⟩
  all_goals exact ⟨nofun, h⟩

variable (C : Finset G.Sets) (F : S.short.Fn) (keep : G.Tail → Prop) (g : S.long.Streams)

/-- A call that asks the keys of a first coin lays the pages out. -/
theorem hops_shape_point {c : HopsCore S} {i : G.Dg × G.K.Λ} (hc : hopsPoint c = some i) (s : HopsShelf S) :
    c.hashes = true ∧ (∀ D a, hopsGrow D c a = D) ∧
    ∃ e : (Fin Y.first.keys → G.Dg) → G.Expansion × G.Tail → c.Ans × HopsShelf S,
      (∀ now d, hopsBelow C F now keep g d c s = e (d i) <$> call (Hash.coin i.1 false i.2)) ∧
      ∀ κ a, (e κ a).2.2 = s.2 ∧ (e κ a).2.1.1 = bookLay Y.first κ (Y.join.symm a.2) s.1.1 := by
  rcases c with (x | ⟨_, _, _⟩ | ⟨rid, o⟩ | ⟨_, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩) |
    (_ | ⟨_, _, _⟩ | ⟨rid, _ | _, o⟩ | ⟨_, _, _, _, _⟩) | q | n | ⟨a, x⟩ <;> cases hc
  · exact ⟨rfl, fun _ _ => rfl, fun κ a => (κ, (bookLay Y.first κ (Y.join.symm a.2) s.1.1, s.1.2), s.2), fun _ _ => rfl,
      fun _ _ => ⟨rfl, rfl⟩⟩
  · refine ⟨rfl, fun _ _ => rfl, fun κ a => ((0, Y.join fun k p => bookLay Y.first κ (Y.join.symm a.2) s.1.1 (κ k, Y.first.number k p)),
      (bookLay Y.first κ (Y.join.symm a.2) s.1.1, s.1.2), s.2), fun now d => ?_, fun _ _ => ⟨rfl, rfl⟩⟩
    simp only [hopsBelow, Hashing.expand, Hashing.ask, serve_seq, serve_call, serve_map, hops_serve_pages, shelve, bind_map_left,
      map_pure, map_bind]
    rfl

/-- All other calls leave pages and named keys as they are, or name keys, or read for the code. -/
theorem hops_shape_other {c : HopsCore S} (hc : hopsPoint c = none) (s : HopsShelf S) :
    (∃ (z : G.Hash) (e : Hash.Ans G z → c.Ans × HopsShelf S), (∀ now d, hopsBelow C F now keep g d c s = e <$> call z) ∧
      (∀ a, (e a).2.2 = s.2 ∧ (e a).2.1.1 = s.1.1) ∧ (∀ x, z = .name x → c.hashes = true) ∧
      ∀ D a, hopsGrow D c (e a).1 ⊆ hopsAdd D z a) ∨
    (∃ p, (∀ now d, hopsBelow C F now keep g d c s = p) ∧ p.Calls (fun _ => true) 0 ∧
      Common.Leaves (fun r => r.2.2 = s.2 ∧ r.2.1.1 = s.1.1) p ∧ ∀ D a, hopsGrow D c a = D) ∨
    (∃ n, c = .fix n) ∨ ∃ u, c = .code (.inr u) := by
  have sub (D : Set G.Dg) (z a) := subset_hopsAdd D z a
  rcases c with (x | ⟨r, k, e⟩ | ⟨rid, o⟩ | ⟨rid, o⟩ | ⟨k, j, i, h, b⟩ | ⟨κ, p⟩ | ⟨b, z⟩) |
    (x | ⟨r, k, e⟩ | ⟨rid, _ | _, o⟩ | ⟨k, j, i, h, b⟩) | (z | u) | n | ⟨a, x⟩
  · exact .inl ⟨.name x, fun a => (a, s), fun _ _ => rfl, fun _ => ⟨rfl, rfl⟩, fun _ _ => rfl, fun _ _ => sub ..⟩
  · exact .inl ⟨.chain r k e, fun a => ((a.1, a.2.2), s), fun _ _ => rfl, fun _ => ⟨rfl, rfl⟩, fun _ _ => rfl, fun _ _ => sub ..⟩
  · cases hc
  · exact .inl ⟨.coin rid true o, fun a => (a.2, s), fun _ _ => rfl, fun _ => ⟨rfl, rfl⟩, fun _ _ => rfl, fun _ _ => sub ..⟩
  · exact .inl ⟨.link k j i h b, fun a => (a, s), fun _ _ => rfl, fun _ => ⟨rfl, rfl⟩, fun _ _ => rfl, fun _ _ => sub ..⟩
  · exact .inr (.inl ⟨_, fun _ _ => rfl, trivial, ⟨rfl, rfl⟩, fun _ _ => rfl⟩)
  · refine .inr (.inl ⟨hopsBelow C F true keep g (Classical.arbitrary _) (.raw (.inr (.salt b z))) s, fun _ _ => rfl, ?_, ?_,
      fun _ _ => rfl⟩) <;> simp only [hopsBelow, shelve, Keyed.fetch] <;> split
    exacts [trivial, fun _ => trivial, ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩]
  · exact .inl ⟨.name x, fun a => (a, s), fun _ _ => rfl, fun _ => ⟨rfl, rfl⟩, fun _ _ => rfl, fun _ _ => sub ..⟩
  · exact .inl ⟨.chain r k e, fun a => ((a.1, 0, a.2.2), s), fun _ _ => rfl, fun _ => ⟨rfl, rfl⟩, fun _ _ => rfl, fun _ _ => sub ..⟩
  · cases hc
  · exact .inl ⟨.coin rid true o, fun a => ((0, a.2), s), fun _ _ => rfl, fun _ => ⟨rfl, rfl⟩, fun _ _ => rfl, fun _ _ => sub ..⟩
  · exact .inl ⟨.link k j i h b, fun a => (a, s), fun _ _ => rfl, fun _ => ⟨rfl, rfl⟩, fun _ _ => rfl, fun _ _ => sub ..⟩
  · refine .inl ⟨z, fun a => (hopsDrop keep z a, s), fun _ _ => rfl, fun _ => ⟨rfl, rfl⟩, ?_, fun D a => ?_⟩
    · rintro x rfl; rfl
    · cases z <;> exact Set.Subset.rfl
  · exact .inr (.inr (.inr ⟨u, rfl⟩))
  · exact .inr (.inr (.inl ⟨n, rfl⟩))
  · exact .inr (.inl ⟨_, fun _ _ => rfl, trivial, ⟨rfl, rfl⟩, fun _ _ => rfl⟩)

theorem hops_below_local (now : Bool) (c : HopsCore S) (s : HopsShelf S) (d d' : G.Dg × G.K.Λ → Fin Y.first.keys → G.Dg)
    (e : ∀ i, hopsPoint c = some i → d i = d' i) : hopsBelow C F now keep g d c s = hopsBelow C F now keep g d' c s := by
  cases hc : hopsPoint c with
  | some i =>
    obtain ⟨-, -, f, a, -⟩ := hops_shape_point C F keep g hc s
    rw [a, a, e i hc]
  | none =>
    rcases hops_shape_other C F keep g hc s with ⟨z, f, a, -⟩ | ⟨p, a, -⟩ | ⟨n, rfl⟩ | ⟨u, rfl⟩
    exacts [by rw [a, a], by rw [a, a], rfl, rfl]

end SeedEngine.Specified.Proof
