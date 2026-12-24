import MoulinHelped.Witness.PackedOnBytes.PassLapEnd
import MoulinHelped.Witness.PackedOnBytes.PassLapRun
import MoulinHelped.Witness.PackedOnBytes.PassOn
open MoulinHelped.Approvals
noncomputable section
namespace MoulinHelped.ByteMove.PkWit.Pass
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped
open MoulinHelped.ByteMove.PkWit.R5 (Tri Sit kit at' ridOf Keys rosterOf lvl)
open MoulinHelped.ByteMove.PkWit.R5.OnBytes (yOf)
open MoulinHelped.Approvals (Does keyOf hashOf)

theorem packed_tP (key : KeyInfo) : packedOn (G := Tri) 0 key = tP key := by rw [packedOn, R5.tri_on_zero]
theorem tP_rounders (key : KeyInfo) : (tP key).rounders = (tP key).holders := by
  have hf : (tP key).f = 1 := by simp [Task.f, Task.committee, Setup.f, Tri, R5.five5]
  have hk : #(tP key).signers ≤ 3 := by show #(univ.filter fun j : Sit => Tri.point j ∈ ({1, 2, 3} : Finset ℕ)) ≤ 3; decide
  have hc : #(tP key).holders ≤ 3 := (card_union_le _ _).trans
    ((Nat.add_le_add_left ((List.toFinset_card_le _).trans (List.length_take_le _ _)) _).trans (by omega))
  rw [Task.rounders, hf, List.take_of_length_le (by rw [length_sort]; exact hc), sort_toFinset]
theorem head_ne (rid₁ : Dig) : (List.ofFn rid₁).headD 0 ≠ (List.ofFn (fun _ => if rid₁ 0 = 0 then 1 else 0 : Dig)).headD 0 := by
  simp only [List.ofFn_succ, List.headD_cons]
  split_ifs with e <;> simp_all
theorem find_rec {rc : List (Sit × Bytes × KeyInfo × (Sit → ℕ))} {name : Bytes} {key : KeyInfo} (home : key.committee = 0)
    (all : ∀ x ∈ rc, x.2.1 = name ∧ x.2.2.1 = key) (each : ∀ j, ∃ keys, (j, name, key, keys) ∈ rc) (j : Sit) :
    ∃ kj, rc.find? (fun y => y.2.1 = name ∧ y.2.2.1.committee = 0 ∧ (j ∈ (univ : Finset Sit) → y.1 = j)) = some (j, name, key, kj) := by
  obtain ⟨kk, hm⟩ := each j
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨_, hm, by simp [home]⟩ :
    (rc.find? (fun y => y.2.1 = name ∧ y.2.2.1.committee = 0 ∧ (j ∈ (univ : Finset Sit) → y.1 = j))).isSome)
  have px : x.2.1 = name ∧ x.2.2.1.committee = 0 ∧ (j ∈ (univ : Finset Sit) → x.1 = j) := by simpa using List.find?_some hx
  obtain ⟨xn, xk⟩ := all x (List.mem_of_find?_eq_some hx)
  refine ⟨x.2.2.2, ?_⟩
  rw [hx]
  obtain ⟨a, b, c, d⟩ := x
  simp only at px xn xk
  rw [px.2.2 (mem_univ _), xn, xk]
theorem packOn_of (Vs : PackValues) (Sts : PkStarts) (Bg : PkBegin) (E : PkEarly) (Lk : PkLock) (Sp : PkStop) : PackOn := by
  intro g T₁ rid₁ wd key home
  obtain ⟨T, hT, hS⟩ := Vs g key (fun _ => if rid₁ 0 = 0 then 1 else 0) home
  refine ⟨T, _, hT, head_ne rid₁, fun tab h L mach pk w m ak => ?_⟩
  obtain ⟨got, hk, ⟨wpk, wro⟩, -, links5, ⟨name, nlen, hall, heach⟩, ⟨r5, rmake, rtab⟩, shares⟩ := ak
  choose keys hf using find_rec home hall heach
  have S₀ : Started L key (packParts (yOf h w.pk) name (Approvals.keyOf g h key.rho key.t)) keys w (L.core m) 0 w m :=
    ⟨⟨rfl, rfl, rfl, links5⟩, fun j hj => absurd hj (Nat.not_lt_zero _),
      ⟨rfl, rfl, r5, List.take_of_length_le (by omega), fun j hj => absurd hj (Nat.not_lt_zero _)⟩⟩
  obtain ⟨w₁, m₁, l₁, S₅, p₁⟩ := starts_all Sts mach.2.2.1 home nlen (by rw [wpk]; exact hk) (by rw [wro, wpk]) hf
    ⟨rmake, r5⟩ shares S₀ (.nil _)
  have lk (j : Sit) := S₅.links j j.2
  choose ls hls fresh using lk
  obtain ⟨ν, hνd⟩ : ∃ ν : Sit → Bytes, ∀ j, ν j = (ls j).nonce := ⟨_, fun _ => rfl⟩
  obtain ⟨f, hfd⟩ : ∃ f : Sit → ℕ, ∀ i, f i = ((w₁.links.find? fun x => x.party = i ∧ ν i = x.nonce).map (·.first)).getD 0 :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨S, sg, skey, sT, sν, sf, srid, ok⟩ := hS ν f
  obtain ⟨g', key', T', B, given, X, p, κ, ν', f', rid'⟩ := S
  simp only at sg skey sT sν sf srid
  subst sg skey sT sν sf srid
  have hν64 (j : Sit) : (ν' j).length = 64 := by rw [hνd]; exact (fresh j).2.2.2.2.2.2.2.2.2.2.1
  have mates (i : Sit) : ∃ l' ∈ w₁.links.find? (fun x => x.party = i ∧ ν' i = x.nonce), l'.first = f' i := by
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨ls i, List.mem_of_getElem? (hls i),
      by simp [(fresh i).1, hνd]⟩ : (w₁.links.find? fun x => x.party = i ∧ ν' i = x.nonce).isSome)
    exact ⟨x, hx, by rw [hfd, hx]; rfl⟩
  have M₀ := mid_start (S := ⟨g', key', T', B, given, X, p, κ, ν', f', _⟩) Bg ok S₅ rtab
    (fun j => ⟨ls j, hls j, (hνd j).symm⟩) mates
  have hrid := rid_pack mach (y := yOf h w.pk) (name := name) (kh := Approvals.keyOf g' h key'.rho key'.t) (by simp [yOf, hashOf]) nlen
    (by simp [Approvals.keyOf, hashOf]) hν64
  have first : AtRound ⟨g', key', T', B, given, X, p, κ, ν', f', _⟩ L (packParts (yOf h w.pk) name (Approvals.keyOf g' h key'.rho key'.t)) tab
      w.pk w.committees w.stored (L.core m).2.runs.length ((w, m.1), m.2) 0 ∅ :=
    ⟨w₁, m₁, l₁, by rw [show lvl 0 ∅ = fun _ => 0 from funext fun j => by simp [lvl]]; exact M₀, p₁⟩
  obtain ⟨w₂, m₂, l₂, M₁₆, p₂⟩ := rounds_to_gate ok E mach hrid hν64 first
  rw [show lvl 16 ∅ = fun _ => 16 from funext fun j => by simp [lvl]] at M₁₆
  obtain ⟨w₃, m₃, l₃, M₁₇, p₃, r₃, q₃⟩ := gate_round ok E mach hrid hν64 M₁₆
  obtain ⟨w₄, m₄, l₄, ML, p₄, r₄⟩ := lock_round ok Lk mach hrid hν64 M₁₇
  have hpk := packed_tP key'
  refine ⟨((w₂, m₂.1), m₂.2), ((w₄, m₄.1), m₄.2), l₂, l₃ ++ l₄, cP, p₂, path_append p₃ p₄, fun x hx => ?_, fun j _ => ?_,
    fun j hj => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · rcases List.mem_append.1 hx with hx | hx
    exacts [r₃ x hx, r₄ x hx]
  · obtain ⟨l, hl, W, -, -, -, eo, -⟩ := M₁₆.links j
    exact ⟨l, hl, W.1, by rw [hpk]; exact W.2.1, W.2.2.2.2.1, W.2.2.2.1, by rw [eo]; simp⟩
  · rw [hpk] at hj
    obtain ⟨l, hl, ps, -⟩ := ML.links j
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := ps hj
    obtain ⟨e, he⟩ := a5
    exact ⟨l, e, hl, a1, by rw [hpk]; exact a2, a3, a4, he, a6, by rw [Link.fields, if_pos a3, a2, a4]; rfl⟩
  · have hi' : i ∉ (tP key').holders := by rw [← hpk]; exact (mem_sdiff.1 hi).2
    obtain ⟨l, hl, -, hh⟩ := ML.links i
    obtain ⟨W, -, -, -, eo, -⟩ := hh hi'
    exact ⟨l, hl, W.1, by rw [hpk]; exact W.2.1, W.2.2.2.2.1, W.2.2.2.1, by rw [eo]; simp [hi'],
      by rw [Link.fields, if_pos W.2.2.2.2.1, W.2.1, W.2.2.2.1]; rfl⟩
  · have hi' : i ∉ (tP key').holders := by rw [← hpk]; exact (mem_sdiff.1 hi).2
    obtain ⟨y, hm, len⟩ := q₃ i hi'
    exact ⟨_, _, y, List.mem_append_left _ hm, by rw [hpk]; exact len⟩
  · have hi' : i ∉ (tP key').rounders := by rw [tP_rounders, ← hpk]; exact (mem_sdiff.1 hi).2
    obtain ⟨l, y, s', hl, a, len⟩ := stop_shows ok Sp mach M₁₆ i rfl
    obtain ⟨l', hl', -, -, -, -, -, es, -⟩ := M₁₆.links i
    rw [hl] at hl'; cases hl'
    rw [if_neg hi'] at es
    have e0 : l.seeds = [] := List.eq_nil_of_length_eq_zero es
    exact ⟨l, y, s', hl, e0, a, by rw [len, e0]; simp⟩
  · intro r s' a
    have hi' : i ∉ (tP key').holders := by rw [← hpk]; exact (mem_sdiff.1 hi).2
    obtain ⟨l, hl, -, hh⟩ := ML.links i
    obtain ⟨-, -, -, -, eo, -⟩ := hh hi'
    exact (refused_stop (s := ((w₄, m₄.1), m₄.2)) hl (by rw [eo]; simp [hi']) r s' a).1
end MoulinHelped.ByteMove.PkWit.Pass
