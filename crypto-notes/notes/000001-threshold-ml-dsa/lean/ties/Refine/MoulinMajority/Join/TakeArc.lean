import Refine.MoulinMajority.Join.MsgForm
import Refine.MoulinMajority.Join.RulesEnds
import Refine.MoulinMajority.Join.TakeRun
open MoulinMajority
noncomputable section
namespace Refine.Moulin
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Refine.Moulin.Msg
variable {G : Setup} {α β γ : Type} (k : Kit G) (X : Tables) (ch : Pick)

def vaultH : (q : StepCall G ⊕ SecretCall G) → GameState G × Safe G × KemState G → Feed → Beneath G q × (GameState G × Safe G × KemState G) × Feed
  | .inl y, b, f => let w := coreAt X ch y b.1 f; ((w.1 : Beneath G (.inl y)), (w.2.1, b.2), w.2.2)
  | .inr y, b, f => let w := safeAt k X ch y b.2 f; ((w.1 : Beneath G (.inr y)), (b.1, w.2.1), w.2.2)
theorem vaultAt_eq (x : Vault G) (b : GameState G × Safe G × KemState G) (f : Feed) :
    vaultAt k X ch x b f = runC ch (vaultH k X ch) (x.answer false) b f := by
  unfold vaultAt; congr 1; funext q b f; cases q <;> rfl

def AlikeL (b : GameState G × Safe G × KemState G) (f : Feed) (L : Line) (p : Low G α) (q : Prg α) : Prop :=
  ∃ a, runC ch (vaultH k X ch) p b f = (a, b, f) ∧ EndsP X q L (.ok a) L

theorem runC_safely (x : SecretCall G) (b : GameState G × Safe G × KemState G) (f : Feed) :
    runC ch (vaultH k X ch) (safely x) b f =
      ((safeAt k X ch x b.2 f).1, (b.1, (safeAt k X ch x b.2 f).2.1), (safeAt k X ch x b.2 f).2.2) := rfl

variable {k X ch} {b : GameState G × Safe G × KemState G} {f : Feed} {L : Line}
theorem AlikeL.pure (a : α) : AlikeL k X ch b f L (Pure.pure a) (Pure.pure a) := ⟨a, rfl, endsP_pure _ _⟩
theorem AlikeL.bind {p : Low G α} {q : Prg α} {g : α → Low G β} {h : α → Prg β} (hp : AlikeL k X ch b f L p q)
    (hg : ∀ a, AlikeL k X ch b f L (g a) (h a)) : AlikeL k X ch b f L (p >>= g) (q >>= h) := by
  obtain ⟨a, h1, h2⟩ := hp
  obtain ⟨c, h3, h4⟩ := hg a
  exact ⟨c, by rw [Msg.runC_bind, h1]; exact h3, endsP_bind_ok h2 h4⟩
theorem AlikeL.map {p : Low G α} {q : Prg α} (hp : AlikeL k X ch b f L p q) (g : α → β) :
    AlikeL k X ch b f L (g <$> p) (g <$> q) := by
  rw [map_eq_pure_bind, map_eq_pure_bind]; exact hp.bind fun a => AlikeL.pure (g a)
theorem AlikeL.seq {p : Low G (α → β)} {q : Prg (α → β)} {p' : Low G α} {q' : Prg α} (hp : AlikeL k X ch b f L p q)
    (hp' : AlikeL k X ch b f L p' q') : AlikeL k X ch b f L (p <*> p') (q <*> q') := by
  rw [seq_eq_bind_map, seq_eq_bind_map]; exact hp.bind fun g => hp'.map g
theorem AlikeL.mapM {δ : Type} (xs : List δ) {g : δ → Low G α} {h : δ → Prg α}
    (hg : ∀ x ∈ xs, AlikeL k X ch b f L (g x) (h x)) : AlikeL k X ch b f L (xs.mapM g) (xs.mapM h) := by
  induction xs with
  | nil => exact AlikeL.pure []
  | cons x xs ih =>
    rw [List.mapM_cons, List.mapM_cons]
    exact (hg x (by simp)).bind fun a => (ih fun y hy => hg y (by simp [hy])).bind fun zs => AlikeL.pure (a :: zs)
theorem AlikeL.ite {c : Prop} [Decidable c] {p p' : Low G α} {q q' : Prg α} (h1 : c → AlikeL k X ch b f L p q)
    (h2 : ¬ c → AlikeL k X ch b f L p' q') : AlikeL k X ch b f L (if c then p else p') (if c then q else q') := by
  split_ifs with hc
  exacts [h1 hc, h2 hc]

set_option maxRecDepth 100000 in
theorem spot_label (x : StreamId) (y : String × List Bytes) (h : x.input = some y) : label y.1 ≠ label "tie" := by
  rcases x with ⟨u, hb, i, j⟩
  cases u <;> cases hb <;> simp only [StreamId.input, Option.some.injEq] at h <;>
    first | (subst h; simp only [Bool.false_eq_true, ↓reduceIte]; decide) | exact absurd h (by simp)

theorem arc_alike (l : Link G) (H : Here G) (o i j : Party G) (hS : Same l H.l)
    (hkey : b.2.1.pairs.getD (l.keys o) [] = H.keys o)
    (hrun : o ∈ l.task.partners l.party → b.2.1.names.getD (l.runs o) [] = H.runs o) :
    AlikeL k X ch b f L (l.streamsFor o i j) (H.arc o i j) := by
  unfold Link.streamsFor Here.arc
  simp only []
  refine (AlikeL.mapM uses fun u _ => ?_).bind fun v => AlikeL.pure _
  have one : ∀ hb, AlikeL k X ch b f L
      (if u = .online then safely (.onlinePad (l.keys o) [l.sid, l.task.part i, l.task.part j] hb)
        else if o ∈ l.task.partners l.party then safely (.draws (l.runs o) (l.streamId i j u hb)) else pure 0)
      (if u = .online then drawnOf hb <$> prfAt (H.keys o) "pad" ([H.l.sid, H.l.task.part i, H.l.task.part j] ++ [le 8 (modulus hb)])
        else if o ∈ H.l.task.partners H.l.party then match (H.l.streamId i j u hb).input with
          | some y => drawnOf hb <$> gAt y.1 (H.runs o :: y.2)
          | none => pure 0
        else pure 0) := fun hb => by
    rw [← hS.rid, ← hS.t, ← hS.party]
    by_cases hu : u = .online
    · rw [if_pos hu, if_pos hu]
      refine ⟨drawnOf hb (X.fn (.prf (H.keys o) (label "pad") (encode ([l.sid, l.task.part i, l.task.part j] ++ [le 8 (modulus hb)])))),
        ?_, endsP_map (endsP_query (ends_fn _ _)) _⟩
      rw [runC_safely, safeAt_late, hkey]
    · rw [if_neg hu, if_neg hu]
      by_cases hp : o ∈ l.task.partners l.party
      · rw [if_pos hp, if_pos hp]
        have hsp : l.streamId i j u hb = H.l.streamId i j u hb := by unfold Link.streamId; rw [hS.t]
        rw [← hsp]
        rcases hy : (l.streamId i j u hb).input with _ | y
        · refine ⟨0, ?_, endsP_pure _ _⟩
          rw [runC_safely]
          rw [safeAt_draws, hy]
          simp only [Option.elim]
        · refine ⟨_, ?_, endsP_map (endsP_query (ends_fn _ _)) _⟩
          rw [runC_safely]
          rw [safeAt_draws, hy]
          simp only [Option.elim]
          rw [hrun hp, Msg.call_g X _ (spot_label _ y hy)]
          have h2 : (l.streamId i j u hb).2.1 = hb := rfl
          rw [h2]
      · rw [if_neg hp, if_neg hp]
        exact AlikeL.pure 0
  exact ((one false).map _).seq (one true)

set_option maxRecDepth 100000 in
theorem label_dither_ne : label "dither" ≠ label "tie" := by decide

theorem named_alike (l : Link G) (H : Here G) (n : ℕ) (hn : l.n = n + 1) (hS : Same l H.l)
    (hkey : ∀ j ∈ (l.task.partyList ++ l.task.receiverList).erase l.party, b.2.1.pairs.getD (l.keys j) [] = H.keys j)
    (hrun : ∀ j ∈ (l.task.partyList ++ l.task.receiverList).erase l.party, j ∈ l.task.partners l.party → b.2.1.names.getD (l.runs j) [] = H.runs j) :
    AlikeL k X ch b f L
      ((((l.task.partyList ++ l.task.receiverList).erase l.party).filter fun j => l.n = 1 ∧ (¬ false ∨ j ∈ G.corrupt ∨ j ∈ l.apart)).mapM fun j =>
        (fun x y => (j, x, y)) <$> l.streamsFor j l.party j <*> l.streamsFor j j l.party)
      (if n = 0 then ((H.l.task.partyList ++ H.l.task.receiverList).erase H.l.party).mapM (fun j =>
        (fun x y => (j, x, y)) <$> H.arc j H.l.party j <*> H.arc j j H.l.party) else pure []) := by
  rw [← hS.t, ← hS.party]
  by_cases h0 : n = 0
  · rw [if_pos h0]
    have hf : (((l.task.partyList ++ l.task.receiverList).erase l.party).filter fun j => l.n = 1 ∧ (¬ false ∨ j ∈ G.corrupt ∨ j ∈ l.apart)) =
        (l.task.partyList ++ l.task.receiverList).erase l.party := List.filter_eq_self.2 fun j _ => by simp [hn, h0]
    rw [hf]
    exact AlikeL.mapM _ fun j hj => ((arc_alike l H j l.party j hS (hkey j hj) (hrun j hj)).map _).seq
      (arc_alike l H j j l.party hS (hkey j hj) (hrun j hj))
  · rw [if_neg h0]
    have hf : (((l.task.partyList ++ l.task.receiverList).erase l.party).filter fun j => l.n = 1 ∧ (¬ false ∨ j ∈ G.corrupt ∨ j ∈ l.apart)) = [] :=
      List.filter_eq_nil_iff.2 fun j _ => by simp [hn, h0]
    rw [hf]
    exact AlikeL.pure []

theorem AlikeL.mapM_map {δ ε : Type} (xs : List δ) (e : δ → ε) {g : δ → Low G α} {h : ε → Prg α}
    (hg : ∀ x ∈ xs, AlikeL k X ch b f L (g x) (h (e x))) : AlikeL k X ch b f L (xs.mapM g) ((xs.map e).mapM h) := by
  induction xs with
  | nil => exact AlikeL.pure []
  | cons x xs ih =>
    rw [List.map_cons, List.mapM_cons, List.mapM_cons]
    exact (hg x (by simp)).bind fun a => (ih fun y hy => hg y (by simp [hy])).bind fun zs => AlikeL.pure (a :: zs)
theorem zipIdx_mapL {δ ε : Type} (xs : List δ) (e : δ → ε) (n : ℕ) : (xs.map e).zipIdx n = (xs.zipIdx n).map (Prod.map e id) := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih => simp [List.zipIdx_cons, ih]
theorem dither_same {l l' : Link G} (hS : Same l l') (c : ℕ) : l.dither c = l'.dither c := by
  unfold Link.dither; rw [hS.rid, hS.nu, hS.t, hS.party]

theorem dith_alike (l : Link G) (H : Here G) (n : ℕ) (hn : l.n = n + 1) (hS : Same l H.l)
    (hseeds : l.seeds.map (b.2.1.names.getD · []) = H.seeds) :
    AlikeL k X ch b f L
      (if l.n = 2 ∧ ¬ false then l.seeds.zipIdx.mapM (fun (x, c) => safely (.dither x (l.dither c) l.task.roundingRow)) else pure [])
      (if n = 1 then H.seeds.zipIdx.mapM (fun (y, c) => (fun v => ditherOf H.l.task.roundingRow (nth v)) <$>
        each 8 fun j => gAt "dither" (y :: H.l.dither c ++ [le 2 j])) else pure []) := by
  by_cases h1 : n = 1
  · rw [if_pos ⟨by omega, by simp⟩, if_pos h1, ← hseeds, zipIdx_mapL]
    refine AlikeL.mapM_map _ _ fun y _ => ?_
    rcases y with ⟨x, c⟩
    refine ⟨ditherOf l.task.roundingRow (nth fun j : Fin 8 => X.fn (.g (label "dither") (encode (b.2.1.names.getD x [] :: l.dither c ++ [le 2 j])))),
      ?_, ?_⟩
    · rw [runC_safely, safeAt_dith]
    · simp only [Prod.map, id]
      rw [← hS.t, ← dither_same hS c]
      have := endsP_map (endsP_each (X := X) 8 (fun j : Fin 8 => gAt "dither" (b.2.1.names.getD x [] :: l.dither c ++ [le 2 j]))
        (fun j => X.call (.g (label "dither") (encode (b.2.1.names.getD x [] :: l.dither c ++ [le 2 j])))) L
        (fun i L' => endsP_query (ends_fn _ _))) (fun v => ditherOf l.task.roundingRow (nth v))
      simp only [Msg.call_g X _ label_dither_ne] at this
      exact this
  · rw [if_neg (fun h => h1 (by omega)), if_neg h1]
    exact AlikeL.pure []
end Refine.Moulin
