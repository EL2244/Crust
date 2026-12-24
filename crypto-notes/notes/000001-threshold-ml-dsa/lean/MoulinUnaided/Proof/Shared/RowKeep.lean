import MoulinUnaided.Proof.Shared.RowBase
import MoulinUnaided.Proof.Shared.RowValues
import MoulinUnaided.Proof.Whole.Channels.ComRows
open Common
noncomputable section
namespace MoulinUnaided.Whole.CrsLayer.Rows
open Classical Finset
open Quantum (Yields yields_bind yields_map yields_all)
open MoulinUnaided.Whole.Parts.Layouts (spends_and)
open MoulinUnaided.Whole.LatticeCommit (Reply)
open MoulinUnaided.Whole.KeyStore (Store)
variable {G : Moulin.Engine.Setup} {F : Moulin.Engine.Face G} {α β γ ι X τ Q : Type} {R : Q → Type} {D : Finset (Fin 256)} {name : Moulin.Engine.Digest G → Moulin.Engine.Piece}
  {gate : ℕ → ℕ} {nb : ℕ} {o : F.Q → Bool}

theorem strings_mono {T : Values} {n m : ℕ} (h : Strings T n) (l : n ≤ m) : Strings T m := h.trans (by exact_mod_cast l)
theorem strings_update {T : Values} {n : ℕ} (h : Strings T n) (x v) : Strings (Function.update T (some x) v) (n + 1) := by
  refine ((Set.encard_le_encard (t := insert x {p | T (some p) ≠ none}) fun p hp => ?_).trans (Set.encard_insert_le _ _)).trans (by
    push_cast; exact add_le_add h le_rfl)
  by_cases e : p = x
  · exact .inl e
  · exact .inr (by simpa [Function.update_of_ne (fun u => e (Option.some.inj u))] using hp)
theorem strings_first (k : Supply D G) (n : ℕ) : Strings k.first.1 n := by simp [Strings, Supply.first]
theorem write_cases {k : Supply D G} {m : Lead G} {T W : Written} (h : W ∈ (k.write m T).support) :
    ∃ x v, W.1 = Function.update T.1 (some x) v :=
  let ⟨_, _, e⟩ := (PMF.mem_support_map_iff _ _ _).1 h; ⟨_, _, congrArg (·.1) e.symm⟩

structure Keeps (h : (x : Tell F ι X) → τ → Prog Q R (x.Reply × τ)) (P : ℕ → ℕ → τ → Prop) : Prop where
  mono : ∀ {a b a' b' t}, P a b t → a ≤ a' → b ≤ b' → P a' b' t
  still : ∀ x t a b, ¬ (x matches .lead _) → P a b t → Yields (h x t) (P a b ·.2)
  lead : ∀ m t a, P a m.n t → Yields (h (.lead m) t) (P (a + 1) (if m.Keys then m.n + 1 else m.n) ·.2)
variable {h : (x : Tell F ι X) → τ → Prog Q R (x.Reply × τ)} {P : ℕ → ℕ → τ → Prop} {t : τ}
variable (h) in
def Holds (p : Telling F ι X β) (t : τ) (S : β → τ → Prop) : Prop := Yields (p.serve h t) fun r => S r.1 r.2
theorem Holds.bind {p : Telling F ι X β} {f : β → Telling F ι X γ} {S S'} (u : Holds h p t S)
    (v : ∀ b t', S b t' → Holds h (f b) t' S') : Holds h (p >>= f) t S' := by
  unfold Holds
  rw [Moulin.Engine.Bridge.fserve_bind]
  exact yields_bind.2 (u.imp fun r hr => v r.1 r.2 hr)
theorem Holds.call {x : Tell F ι X} {S : τ → Prop} (u : Yields (h x t) (S ·.2)) : Holds h (Common.call x) t fun _ => S :=
  yields_bind.2 u
variable (K : Keeps h P)
include K
theorem holds_still (x : Tell F ι X) {a b} (u : P a b t) (hx : ¬ (x matches .lead _) := by exact nofun) :
    Holds h (Common.call x) t fun _ => P a b := .call (K.still x t a b hx u)
theorem holds_opens (c) {u : Book G ι} (p : P u.notes.sent.length u.moments.length t) :
    Holds h (opens c u) t fun z => P z.2.notes.sent.length z.2.moments.length := by
  refine (holds_still K (.move .look) p).bind fun seen t p => ?_
  split
  swap
  · exact p
  dsimp only
  split
  · exact p
  split
  swap
  · exact p
  rename_i j d e _ _ _ y _
  have fin {t a b} (p : P a b t) {q : Prop} {i : Decidable q} (d l) :
      Holds h (if q then Common.call (Tell.last d l) else pure () : Telling F ι X Unit) t fun _ => P a b := by
    split
    exacts [holds_still K _ p, p]
  split
  · split
    · rename_i now
      refine (Holds.call (K.lead ⟨u.moments.length, _, _, _, _, _, _, _⟩ t _ p)).bind fun y t p => (fin p ..).bind fun _ t p => ?_
      refine K.mono p le_rfl ?_
      dsimp only
      split_ifs with a b
      exacts [by simp, absurd ⟨now, a⟩ b, by simp, le_rfl]
    · exact (fin p ..).bind fun _ t p => K.mono p (Nat.le_succ _) (by dsimp only; split <;> simp)
  · exact (fin p ..).bind fun _ t p => K.mono p (Nat.le_succ _) (by dsimp only; split <;> simp)
theorem holds_layer {μ} (x : Moulin.Engine.Act (upper F)) {u : Book G ι} (p : P u.notes.sent.length u.moments.length t) :
    Holds h (layer D name gate nb μ x u) t fun z => P z.2.notes.sent.length z.2.moments.length := by
  rcases x with ((y | s) | ⟨j, k⟩ | n | d | ⟨n, v⟩ | ⟨n, r, q, f⟩ | _) | y
  · exact (holds_still K (.move (.base (y, none))) p).bind fun _ _ p => p
  · exact (holds_still K (.block s) p).bind fun _ _ p => p
  · simp only [layer]
    split
    · exact p
    split
    swap
    · exact p
    refine (holds_still K (.move .look) p).bind fun _ _ p => (holds_still K (.start ..) p).bind fun y _ p => ?_
    cases y
    · exact p
    exact (holds_still K (.ring _) p).bind fun _ _ p => (holds_still K (.ring _) p).bind fun _ _ p _ _ => p
  · exact (holds_still K (.move (.audit n)) p).bind fun _ _ p => p
  · exact p
  · refine (holds_still K (.move .look) p).bind fun _ _ p => ?_
    split
    · split
      · refine (holds_still K (.move (.pass ..)) p).bind fun y _ p => ?_
        cases y <;> exact p
      · exact p
    · exact p
  · have go (u : Book G ι) {t} (p : P u.notes.sent.length u.moments.length t) : Holds h (Common.call (Tell.move (.reply n r q f)) >>=
        fun y : Moulin.Engine.Seen G => (fun z => (((y, z.1), z.2) : (Moulin.Engine.Seen G × List ℕ) × Book G ι)) <$> opens n u) t
        fun z => P z.2.notes.sent.length z.2.moments.length :=
      (holds_still K (.move (.reply n r q f)) p).bind fun _ _ p => (holds_opens K n p).bind fun _ _ p => p
    refine (holds_still K (.move .look) p).bind fun _ _ p => ?_
    repeat' split
    all_goals first
      | exact (holds_still K (.move (.audit n)) p).bind fun _ _ p => p
      | exact go _ p
      | exact (holds_still K (.ask _) p).bind fun _ _ p => (holds_still K (.fix ..) p).bind fun _ _ p => go _ p
  · exact (holds_still K (.move .look) p).bind fun _ _ p => p
  · exact (holds_still K (.ask y) p).bind fun _ _ p => p
omit K

theorem keeps_plain (k : Supply D G) : Keeps (plainT (F := F) name k) fun a b T => Sparse ((T.1, a), T.2.1, b) := by
  refine ⟨fun p l l' => ⟨p.1.trans (by exact_mod_cast l), strings_mono p.2 l'⟩, fun x t a b hx p => ?_, fun m t a p => ?_⟩
  · rcases x with (_ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ | _
    case move.pass =>
      refine ⟨le_rfl, fun _ => ?_⟩
      dsimp only [Prog.bind]
      split
      exacts [yields_map.2 (yields_all _ fun _ => p), p]
    case fix =>
      simp only [plainT]
      split
      exacts [yields_map.2 (yields_all _ fun _ => p), p]
    all_goals first | exact yields_map.2 (yields_all _ fun _ => p) | exact p | exact absurd rfl hx
  · refine ⟨le_rfl, fun v z _ => ?_⟩
    have one (W : Written) (h : Strings W.1 (if m.Keys then m.n + 1 else m.n)) : Sparse ((v.elim t.1 fun v =>
        Function.update t.1 (name m.d.near, m.e, k.total m) (some (m.e.mix v z)), a + 1), W.1, if m.Keys then m.n + 1 else m.n) := by
      cases v
      exacts [⟨p.1.trans (by simp), h⟩, ⟨LatticeCommit.Few.update p.1 _ _, h⟩]
    by_cases e : m.Keys
    · simp only [if_pos e] at one ⊢
      intro W hW
      obtain ⟨x, v, e⟩ := write_cases hW
      exact one W (e ▸ strings_update p.2 x v)
    · simp only [if_neg e] at one ⊢
      exact one _ p.2
variable (D name gate nb o) in
theorem leads_plain (P : Passing) (j) : Hop.ShapedAbove (plain (F := F) (α := α) D name gate nb) (marks o)
    (Moulin.Engine.Move.isOra (F := Relaxed.coordinator (Named F D)) (Sum.elim (fun y => o y.1) fun _ => false))
    (fun s => ((s.2.2.1, s.2.1.notes.sent.length), s.2.2.2.1, s.2.1.moments.length)) Sparse (max · 1) 1 5 j False := by
  obtain ⟨⟨ans, r⟩, a, b⟩ := P G F α D name gate nb o
  have few {c w} (h : (plain (F := F) (α := α) D name gate nb).Steps (marks o) c (fun _ => True) w) :
      (plain (F := F) (α := α) D name gate nb).Steps (marks o) c
        (fun s => Sparse ((s.2.2.1, s.2.1.notes.sent.length), s.2.2.2.1, s.2.1.moments.length)) w :=
    ⟨fun i => ⟨by show Set.encard _ ≤ _; simp, strings_first (i.1.1, i.2) _⟩, fun x s hx hs => (spends_and (h.host x s hx trivial) (by
        rw [plain_host]; exact yields_map.2 (holds_layer (keeps_plain s.1) x hs))).imp fun _ _ h => h.2, fun _ _ _ => trivial⟩
  refine ⟨fun d => ans (d.1.1, d.2.1, false), _, ⟨fun s x hx => ?_, fun d => r.weigh _⟩, few a, few b, fun _ h => h, False.elim⟩
  have flag : (plain (F := F) (α := α) D name gate nb).host x s = (fun y => (y.1, s)) <$>
      (plain (F := F) (α := α) D name gate nb).host x (s.1, s.2.1, s.2.2.1, s.2.2.2.1, false) := by
    rcases x with ((y | z) | _ | _ | _ | _ | _ | _) | p
    · rfl
    · show (_ <$> Prog.bind (plainT name s.1 (.block z) s.2.2) _) = _ <$> _ <$> Prog.bind (plainT name s.1 (.block z) _) _
      simp only [plainT]
      cases s.2.2.2.1 z <;> rfl
    iterate 6 cases hx
    show (_ <$> Prog.bind (plainT name s.1 (.ask p) s.2.2) _) = _ <$> _ <$> Prog.bind (plainT name s.1 (.ask p) _) _
    simp only [plainT]
    cases s.2.2.1 p <;> rfl
  exact flag.trans ((congrArg _ (r.host _ x hx)).trans (Functor.map_map ..))
end MoulinUnaided.Whole.CrsLayer.Rows
