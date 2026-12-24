import MoulinMajority.Sealed.OnBytes.Chosen.Proof.TablesBase
import MoulinMajority.Sealed.OnBytes.Chosen.Proof.World
/-! # The draws of the vault are cells of a table -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Chosen
open Common hiding put put_self put_ne
open Classical Function Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup
  Cells eager ideal named Room moves
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof MoulinMajority.Threshold
open scoped ENNReal
variable {G : Setup} {α β : Type}

abbrev RealAns (G : Setup) : Oracle G ⊕ Kem G → Type := Two (Oracle.Ans G) Kem.Ans
def kemLaw : (x : Kem G) → PMF x.Ans | .encaps .. => unif _ | .secret .. => unif _
abbrev realLaw (G : Setup) : (z : Oracle G ⊕ Kem G) → PMF (RealAns G z) := laws (Oracle.law G) kemLaw
abbrev Knows (G : Setup) := List (Option (Party G) × Party G × Ct)
def kemAt (c : Option (Party G)) : (x : Kem G) → Knows G → Real G (x.Ans × Knows G)
  | .encaps j m, l => .ask (.inr (.encaps j m)) fun y => .ret (y, (c, j, y) :: l)
  | .secret j y, l => if c = some j ∨ (c, j, y) ∈ l then .ask (.inr (.secret j y)) fun k => .ret (k, l) else .ret (0, l)
def linkedAt (i : Party G) : (x : Oracle G ⊕ Kem G) → Knows G → Real G (RealAns G x × Knows G)
  | .inl z, l => .ask (.inl z) fun y => .ret (y, l) | .inr x, l => kemAt (some i) x l
def withCells : (x : Svc G) → Thin G → Real G (x.Ans × Thin G)
  | .ora z, K | .side z, K => .ask (.inl (.inl (.inl z))) fun y => .ret (y, K)
  | .ask x, K => .ask (.inl (.inl (.inr x))) fun y => .ret (y, K)
  | .more x, K => .ask (.inl (.inr x)) fun y => .ret (y, K)
  | .key p, K => pure (if Shut p then 0 else K.1.1 p, K)
  | .hedge i, K => pure (if i ∈ G.corrupt then K.1.2 i else 0, K)
  | .kem c x, K => (fun y => (y.1, K.1, y.2)) <$> kemAt c x K.2
  | .wish i x, K => (fun y => (y.1, K.1, y.2)) <$> (x.real i (fun j => K.1.1 (pairOf i j)) (K.1.2 i)).serve (linkedAt i) K.2
structure Filed (z : Vault G) (T : Tab (Oracle.Ans G)) (l : Knows G) (T' : Tab (RealAns G)) : Prop where
  (base : ∀ x, T x = T' (.inl x)) (made : ∀ j m, z.made.lookup (j, m) = T' (.inr (.encaps j m)))
  (secret : ∀ j c, z.secrets.lookup (j, c) = T' (.inr (.secret j c))) (knows : z.knows = l)
variable {z : Vault G} {T : Tab (Oracle.Ans G)} {l : Knows G} {T' : Tab (RealAns G)} {d : ℝ≥0∞}
theorem Filed.ask (h : Filed z T l T') (x : Oracle G) {k : Oracle.Ans G x → Prog _ (Oracle.Ans G) Bool} {k' : Oracle.Ans G x → Real G Bool}
    (u : ∀ y T T', Filed z T l T' → lazy (Oracle.law G) (k y) T true ≤ lazy (realLaw G) (k' y) T' true + d) :
    lazy (Oracle.law G) (.ask x k) T true ≤ lazy (realLaw G) (.ask (.inl x) k') T' true + d := by
  refine both_ask (ν := Oracle.law G) (ν' := realLaw G) (z := x) (z' := .inl x) (fun v => v) (PMF.map_id _) (Option.map_id'.trans (h.base x))
    fun v => u v _ _ ⟨fun y => ?_, fun j m => ?_, fun j c => ?_, h.knows⟩
  · by_cases e : y = x
    · cases e; rw [put_self, put_self]
    · rw [put_ne _ _ e, put_ne _ _ fun w => e (Sum.inl.inj w)]; exact h.base y
  · rw [put_ne _ _ (by nofun)]; exact h.made j m
  · rw [put_ne _ _ (by nofun)]; exact h.secret j c
theorem Filed.kem (h : Filed z T l T') (c) (x : Kem G) {k : x.Ans × Vault G → Prog _ (Oracle.Ans G) Bool} {k' : x.Ans × Knows G → Real G Bool}
    (u : ∀ y z T l T', Filed z T l T' → lazy (Oracle.law G) (k (y, z)) T true ≤ lazy (realLaw G) (k' (y, l)) T' true + d) :
    lazy (Oracle.law G) (x.serve c z >>= k) T true ≤ lazy (realLaw G) (kemAt c x l >>= k') T' true + d := by
  cases x with
  | encaps j m =>
    have next (y : Ct) : Filed { z with made := ((j, m), y) :: z.made, knows := (c, j, y) :: z.knows } T ((c, j, y) :: l) (put T' (.inr (.encaps j m)) y) := by
      refine ⟨fun x => (h.base x).trans (put_ne _ _ (by nofun)).symm, fun j' m' => ?_, fun j' y' => (h.secret j' y').trans (put_ne _ _ (by nofun)).symm,
        congrArg _ h.knows⟩
      by_cases e : (j', m') = (j, m)
      · cases e; rw [put_self]; simp
      · rw [put_ne _ _ fun w => e (by cases w; rfl), ← h.made, List.lookup_cons, beq_false_of_ne e]
    have e := h.made j m
    rw [Kem.serve, bind_map_left]
    rcases w : z.made.lookup (j, m) with _ | y <;> rw [w] at e
    · refine (lazy_drawn ..).trans_le (le_trans ?_ (add_le_add (lazy_new _ e.symm).ge le_rfl))
      rw [← avg_plus]; exact avg_le_avg fun y _ => u y _ _ _ _ (next y)
    · have := next y
      rw [put_same e.symm] at this
      show _ ≤ lazy (realLaw G) (.ask (.inr (.encaps j m)) fun y => k' (y, (c, j, y) :: l)) T' true + d
      rw [lazy_ask_some _ e.symm]; exact u y _ _ _ _ this
  | secret j y =>
    obtain rfl := h.knows
    rw [Kem.serve, kemAt]
    split_ifs with a
    swap; · exact u _ _ _ _ _ h
    have next (s : Short) : Filed { z with secrets := ((j, y), s) :: z.secrets } T z.knows (put T' (.inr (.secret j y)) s) := by
      refine ⟨fun x => (h.base x).trans (put_ne _ _ (by nofun)).symm, fun j' m' => (h.made j' m').trans (put_ne _ _ (by nofun)).symm, fun j' y' => ?_, rfl⟩
      by_cases e : (j', y') = (j, y)
      · cases e; rw [put_self]; simp
      · rw [put_ne _ _ fun w => e (by cases w; rfl), ← h.secret, List.lookup_cons, beq_false_of_ne e]
    have e := h.secret j y
    rw [bind_map_left]
    rcases w : z.secrets.lookup (j, y) with _ | s <;> rw [w] at e
    · refine (lazy_drawn ..).trans_le (le_trans ?_ (add_le_add (lazy_new _ e.symm).ge le_rfl))
      rw [← avg_plus]; exact avg_le_avg fun s _ => u s _ _ _ _ (next s)
    · have := next s
      rw [put_same e.symm] at this
      show _ ≤ lazy (realLaw G) (.ask (.inr (.secret j y)) fun s => k' (s, z.knows)) T' true + d
      rw [lazy_ask_some _ e.symm]; exact u s _ _ _ _ this
theorem Filed.real (i : Party G) (p : Real G α) {k : α × Vault G → Prog _ (Oracle.Ans G) Bool} {k' : α × Knows G → Real G Bool}
    (u : ∀ y z T l T', Filed z T l T' → lazy (Oracle.law G) (k (y, z)) T true ≤ lazy (realLaw G) (k' (y, l)) T' true + d) :
    ∀ z T l T', Filed z T l T' → lazy (Oracle.law G) (p.serve (linked i) z >>= k) T true ≤ lazy (realLaw G) (p.serve (linkedAt i) l >>= k') T' true + d := by
  induction p with
  | ret a => exact u a
  | draw q f ih =>
    intro z T l T' h
    refine (lazy_drawn q _ T).trans_le (le_trans ?_ (add_le_add (lazy_drawn q _ T').ge le_rfl))
    rw [← avg_plus]; exact avg_le_avg fun b _ => ih b z T l T' h
  | ask x f ih =>
    intro z T l T' h
    show lazy _ ((linked i x z >>= _) >>= k) T true ≤ lazy _ ((linkedAt i x l >>= _) >>= k') T' true + d
    rw [LawfulMonad.bind_assoc, LawfulMonad.bind_assoc]
    rcases x with x | x
    · exact h.ask x fun y T T' h => ih y z T l T' h
    · exact h.kem (some i) x fun y z T l T' h => ih y z T l T' h
def celled (G : Setup) : Game Unit (Svc.Ans (G := G)) Bool :=
  .on (realLaw G) (.draw (unif (Keys G)) fun K => .ret ((), K, [])) withCells fun b _ => pure b
theorem keyed_le (B : Caller (Svc.Ans (G := G))) : (keyed G).chance B ≤ (celled G).chance B := by
  have := counted_chance (ν := Oracle.law G) (ν' := realLaw G) (h := withKeys) (h' := withCells) (o := fun _ => false) (ε := 0)
    (Rel := fun s T t T' => s.1 = t.1 ∧ Filed s.2 T t.2 T') le_rfl (fun x s T t T' W W' d r h => ?_) (l := fun b _ => b) (l' := fun b _ => b)
    (fun _ _ _ _ _ _ => rfl) (unif (Keys G)) (fun _ => ()) (fun K => (K, {})) (fun K => (K, [])) (fun K => ⟨rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl⟩)
    B 0 fun _ => Sessions.calls_none _
  · rw [mul_zero, add_zero] at this; exact this
  obtain ⟨K, z⟩ := s
  obtain ⟨K', l⟩ := t
  obtain ⟨rfl, r⟩ : K = K' ∧ Filed z T l T' := r
  refine le_trans ?_ (add_le_add le_rfl le_self_add)
  cases x with
  | ora x | side x => exact r.ask (.inl (.inl x)) fun y T T' r => h y _ T _ T' ⟨rfl, r⟩
  | ask x => exact r.ask (.inl (.inr x)) fun y T T' r => h y _ T _ T' ⟨rfl, r⟩
  | more x => exact r.ask (.inr x) fun y T T' r => h y _ T _ T' ⟨rfl, r⟩
  | key | hedge => exact h _ _ _ _ _ ⟨rfl, r⟩
  | kem c x =>
    rw [withKeys, withCells, bind_map_left, bind_map_left]
    exact r.kem c x fun y z T l T' r => h y (K, z) T (K, l) T' ⟨rfl, r⟩
  | wish i x =>
    rw [withKeys_wish, withCells, bind_map_left, bind_map_left]
    exact Filed.real i _ (fun y z T l T' r => h y (K, z) T (K, l) T' ⟨rfl, r⟩) z T l T' r
end MoulinMajority.Sealed.OnBytes.Chosen
