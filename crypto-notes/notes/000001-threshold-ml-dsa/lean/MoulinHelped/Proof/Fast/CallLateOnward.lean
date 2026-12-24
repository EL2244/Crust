import MoulinHelped.Proof.Fast.CallLateBrief
import MoulinHelped.Proof.Fast.CallLateShort
noncomputable section
namespace MoulinHelped.ByteBlame.Road.Help.CallWire
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped.Linking MoulinHelped.Linking.Keep MoulinHelped.Linking.Mch
open MoulinHelped.Fast.CallWire (ShortAt onward_moves replySums sumPieces cut_sums)
variable {G : Setup} {g : Fix'} {z : St G} {l l' : Link G} {K : Party G → Party G → ℕ} {j : Party G}

def liveOf (l : Link G) (s : Outgoing G OutputShares) : Link G := match s.step with
  | .testValue y => { l with live := (List.range 32).countP (y · ≠ none) } | _ => l
theorem liveOf_live (l : Link G) (s : Outgoing G OutputShares) : (liveOf l s).live = liveAt s l.live := by
  unfold liveOf liveAt; cases s.step <;> rfl
theorem liveOf_like (l : Link G) (s : Outgoing G OutputShares) : Like l (liveOf l s) := by
  unfold liveOf; cases s.step <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem short_fields (u : Like l l') (live : l'.live = l.live) (hs : l.fast = true) : l'.fields = l.fields := by
  rw [Link.fields, Link.fields, u.t, u.n, u.tries, u.start, u.short, live, hs]
  simp only [if_true]
theorem fields_sums (hs : l.fast = true) (tr : l.attempts ≠ 0) : ∀ f ∈ l.fields, ∃ T x, f = .sum T x := by
  intro f hf
  rw [Link.fields, if_neg tr, hs, if_pos rfl] at hf
  generalize l.n - l.start = n at hf
  rcases n with _ | _ | _ | _ | n <;> simp [fastRounds] at hf <;> exact ⟨_, _, hf⟩
theorem listed_sums (hf : ∀ f ∈ l.fields, ∃ T x, f = .sum T x) (v : MoulinMajority.Vals) (i : Party G) :
    (Cut.mk ((sumPieces l v).map fun y => ((y.1.1, y.1.2.1), y.2)) []).listed i = none := by
  simp only [Cut.listed, Option.map_eq_none_iff, List.find?_eq_none, List.mem_map]
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨f, hf', hy⟩ := List.mem_flatMap.1 hy
  obtain ⟨T, x, rfl⟩ := hf f hf'
  simp only [List.mem_singleton] at hy
  subst hy
  simp
theorem WentShort.link {g : Fix'} {c : ℕ} {q : PostCommit G Unit} {w : Option Bytes} {z : St G} (h : WentShort g l K j c q w z) :
    ∃ L : Link G, z.1.links[c]? = some L ∧ L.party = j := by
  obtain ⟨l', e, x, h1, h2, -⟩ := h
  cases x <;> exact ⟨_, h2.1, h1.seat⟩
theorem like_put (b : Message G) : Like l (putLink l b) := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem put_open (hs : l.fast = true) (tr : l.attempts ≠ 0) (n3 : l.n < l.start + 3) (b : Message G) : (putLink l b).isOpen = true := by
  simp only [putLink, Bool.not_eq_true', List.any_eq_false]
  intro f hf
  obtain ⟨T, x, rfl⟩ := fields_sums hs tr f hf
  simp only [hs, if_true, decide_eq_true_eq]
  omega

end MoulinHelped.ByteBlame.Road.Help.CallWire
