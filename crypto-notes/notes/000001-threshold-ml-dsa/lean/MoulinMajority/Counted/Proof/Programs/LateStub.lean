import MoulinMajority.Counted.Proof.Programs.LateCount
open Common Cost
noncomputable section
namespace MoulinMajority.Counted.Programs
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val
open Cost.Data (code)
variable {G : Setup}

inductive Start
  | keying (rid : Dig) (no of : ℕ) | loading (key : KeyInfo) (word : Vals) (told : ℕ → Option (ℕ → Moulin.Fp))
  | signing (p : ReadyBatch) (ts : List ℕ) (m : Bytes) | handing (key : KeyInfo) (ρ no : ℕ)
def Start.flow (t : Task G) (i : Party G) : Start → PostCommit G (Option ReadyBatch)
  | .keying rid no of => (fun _ => none) <$> keygenFinish t i rid no of
  | .loading key word told => some <$> openMaskedKey t i key word told
  | .signing p ts m => (fun _ => none) <$> MoulinMajority.signing t i p ts m
  | .handing key ρ no => (fun _ => none) <$> resharing t i key ρ no
def tries : _root_.Cost.Rep (List ℕ) := fun ts w => many (sized 9) 32 ts w ∧ ∀ τ ∈ ts, τ < 32
def start (β : ℕ) (t : Task G) : _root_.Cost.Rep Start := fun s w => match s with
  | .keying rid no of => w = tuple [num 0, code rid, num no, num of] ∧ no < 2 ^ 300 ∧ of < 2 ^ 300
  | .loading key word told => ∃ a b c, w = tuple [num 1, a, b, c] ∧ record key a ∧ vals word b ∧ table (maybe vecP) told c ∧
      ∀ τ, 32 ≤ τ → told τ = none
  | .signing p ts m => ∃ a b c, w = tuple [num 2, a, b, c] ∧ pool p a ∧ tries ts b ∧ sized β m c
  | .handing key ρ no => w = tuple [num 3, num no] ∧ no < 2 ^ 300 ∧ ∃ S, t = .reshare S key ρ

def Start.span : Start → ℕ | .keying .. => 9 | .loading .. => 3 | .signing .. => 8 | .handing .. => 6
def Start.opens : Start → ℕ | .signing .. => 1 | _ => 0
theorem late_span (t : Task G) (i : Party G) (s : Start) : Within (s.flow t i) s.span := by
  cases s
  exacts [Late.within_map (Late.within_keying ..), Late.within_map (Late.within_loading ..), Late.within_map (Late.within_signing ..),
    Late.within_map (Late.within_handing ..)]
theorem late_within (t : Task G) (i : Party G) (s : Start) : Within (s.flow t i) 16 := (late_span t i s).mono (by cases s <;> simp [Start.span])
theorem late_opens (t : Task G) (i : Party G) (s : Start) : Asks 2 (s.flow t i) s.opens := by
  cases s
  exacts [Late.asks_map (Late.asks_keying _ _ _ _ _), Late.asks_map (Late.asks_loading _ _ _ _ _), Late.asks_map (Late.asks_signing _ _ _ _ _),
    Late.asks_map (Late.asks_handing _ _ _ _ _)]
theorem late_twice (t : Task G) (i : Party G) (s : Start) : Asks 2 (s.flow t i) 2 :=
  Late.asks_le (late_opens t i s) (by cases s <;> simp [Start.opens])
theorem late_asks (t : Task G) (i : Party G) (s : Start) : Asks 3 (s.flow t i) 3 :=
  Late.asks_le (Late.asks_more (by decide) (late_twice t i s)) (by decide)
end MoulinMajority.Counted.Programs
