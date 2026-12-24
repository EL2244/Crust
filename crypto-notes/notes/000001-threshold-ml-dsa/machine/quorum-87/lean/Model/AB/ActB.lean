import Model.AB.ActA
/-! The line under a step, and the mode of a resharing on the line. -/
namespace E2E.AB
open Lean.Grind MM Fields Classical Skel Skel.Dist E2E.AD E2E.AD.UB E2E.AL
open E2E.PB (PH Tb lz ex ofD IsPass kept lawK hk hidK hidB xOf shiftOf liveOf wsOf psiOf SeedT HasPh Covers passOf vadd)
open AW (QS AS kindOf StS Us Lt funZ)
attribute [local instance] Semiring.natCast Ring.intCast

attribute [local irreducible] Par.step unifT FitS
variable {c : Cx} {h : VHA} {s : S1} {σ : SE} {z : c.Z} {τ : Tb} (A : At c h s σ z τ) {q : VQ} {a : VA} {n : Nat} {b : LR} {y : HR} {x : RunIn}
theorem kap_vec (k : FKey) (e : Nat → Fq) : (kap k e).vec.sec = kap k e := by
  rw [PB.Ra.vec_sec]
  refine PB.Tr.Sec.ext' (fun n => ?_) fun n => ?_ <;> dsimp only <;> split
  · rfl
  · rename_i w; show 0 = (hk k).p n + 0; rw [(PB.Ra.hk_out k).1 n w]; grind
  · rfl
  · rename_i w; show 0 = (hk k).q n + (if n < 1792 then e n else 0); rw [(PB.Ra.hk_out k).2 n w, if_neg w]; grind
include A
theorem At.twin (e : s.runs[n]? = some (b, y)) : ∃ y', σ.c.runs[n]? = some (b, y') := by
  have := congrArg (·[n]?) A.r.blind.1
  simp only [List.getElem?_map, e, Option.map_some, Option.map_eq_some_iff] at this
  obtain ⟨⟨b', y'⟩, u, rfl⟩ := this
  exact ⟨y', u⟩
theorem At.line (hq : Acts q) (nj : ∀ n i l k s, q ≠ .join n i l k s)
    (fs : (VH.firsts ((q, a) :: flat h) .keygen)[c.j]? = (VH.firsts (flat h) .keygen)[c.j]?) :
    (∀ m, m ∈ σ.lin ↔ ∃ n0, (VH.firsts ((q, a) :: flat h) .keygen)[c.j]? = some n0 ∧ VH.Root ((q, a) :: flat h) m n0) ∧
    ∀ m ∈ σ.lin, ∀ m' k' d, VH.Parent ((q, a) :: flat h) m m' k' d → σ.ix m' = some (σ.par m).1 ∧ (σ.par m).2 = d := by
  have st : ∀ n i p k d, q = .store n i p k d → ∀ m j k' d', ¬ (flat h).Stored m j p k' d' := fun _ _ _ _ _ e => absurd e (hq.store _ _ _ _ _)
  refine ⟨fun m => ?_, fun m hm m' k' d p => A.r.par m hm m' k' d (A.hs.parent_cons nj st p)⟩
  rw [fs, A.r.lin]
  exact exists_congr fun n0 => and_congr_right fun e => ⟨(Le.cons _ _).root,
    A.hs.root_cons nj st (A.hs.firsts_lt (List.mem_of_getElem? e))⟩
theorem At.first_iff (e : s.runs[n]? = some (b, y)) (k : b.R.kind = .keygen) : n ∈ (flat h).firsts .keygen ↔ b.cs.isSome := by
  have r := A.base.run n _ e
  have nr : ¬ b.R.kind = .reshare := by rw [k]; nofun
  rw [PB.mem_firsts, A.par e]
  refine ⟨fun ⟨⟨i, cs, p⟩, _⟩ => ?_, fun w => ⟨r.cs w, congrArg some k⟩⟩
  rcases (r.pass i cs p).2.2 with w | ⟨-, w⟩
  · rw [r.md.1 nr] at w; cases w
  · rw [if_neg nr] at w; show b.cs.isSome; rw [show b.cs = _ from w]; rfl
theorem At.firsts (e : s.runs[n]? = some (b, y)) (hp : ∀ m, passOf (q, a) = some m → m = n ∧ (b.R.kind = .keygen → b.cs = none → s.nk ≠ c.j)) :
    (VH.firsts ((q, a) :: flat h) .keygen)[c.j]? = (VH.firsts (flat h) .keygen)[c.j]? := by
  by_cases w : ∀ m, passOf (q, a) = some m → ((flat h).pars[m]?).map (·.kind) = some .keygen → m ∈ (flat h).firsts .keygen
  · rw [A.hs.firsts_same w]
  · simp only [Classical.not_forall] at w
    obtain ⟨m, w1, w2, w3⟩ := w
    obtain ⟨rfl, u⟩ := hp m w1
    have k : b.R.kind = .keygen := by rw [A.par e] at w2; exact Option.some.inj w2
    have u := u k (by rw [A.first_iff e k] at w3; simpa using w3)
    rw [A.base.nk] at u
    rw [A.hs.firsts_new w1 w2 w3]
    by_cases v : c.j < (VH.firsts (flat h) .keygen).length
    · exact List.getElem?_append_left v
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
theorem At.fixedK (e : s.runs[n]? = some (b, y)) (hn : n ∈ σ.lin) (k : b.R.kind = .keygen) : b.cs.isSome := by
  obtain ⟨n0, u, v⟩ := (A.r.lin n).1 hn
  exact (A.first_iff e k).1 (A.hs.root_of_keygen v (A.par e) k ▸ List.mem_of_getElem? u)
theorem At.arm (e : s.runs[n]? = some (b, y)) (hn : n ∈ σ.lin) (t : b.Turn x) (all : b.All) : ∃ K κ u,
    mode (b, y) x = (b.arm fun i => (σ.disk (σ.par n) i).sec, { y with K := K, κ := κ }) ∧ σ.e = some u ∧ κ = kap c.k u ∧
      ∀ i : Id, i.val < 128 → K i = sto c.k z (σ.par n) i := by
  have r := A.base.run n _ e
  have ok : b.R.Ok := A.hs.ok n _ (A.par e)
  obtain ⟨m, rm, k', u, -, -, -, sh, -, -, eu, -, -, fit, cc, ky⟩ := A.loads hn e (by show b.R.kind ≠ _; rw [t.1]; nofun)
  have sub : b.R.hon b.R.S ⊆ olds := fun j w => mem_olds.2 (ok.S_old j (PB.Tr.mem_hon.1 w).1)
  obtain ⟨e1, e2⟩ := ext_fit (o := fun j => (y.key j).sec) fit sub (PB.Tr.hon_distP ok) (PB.Tr.hon_distQ ok) (PB.Tr.hon_len ok) fun j w => by
    obtain ⟨src, jn⟩ := r.join j (all j (PB.hon_S_sub w))
    rw [show y.key j = _ from r.key j src jn]; exact ky j (PB.Tr.mem_hon.1 w).1 src jn
  rcases mode_cases (b, y) x with ⟨w, -⟩ | ⟨-, ⟨-, w⟩ | ⟨w, -⟩⟩
  · exact absurd t w
  · refine ⟨_, _, u, w.trans (congrArg (·, _) ?_), eu, by rw [show secOf _ _ = _ from e2]; exact kap_vec _ _, fun i l => e1 i (mem_olds.2 l)⟩
    unfold LR.arm
    rw [least_congr (K' := fun i => (σ.disk (σ.par n) i).sec) fun i l => ?_]
    rw [e1 i (mem_olds.2 (PB.Tr.mem_cOld.1 l).1)]
    unfold SE.disk sto; rw [sh.sh i ((cc i).2 l)]
  · exact absurd (by dsimp only; rw [e2]; exact PB.Tr.FitS.congr fit e1) w

end E2E.AB
