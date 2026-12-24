import Signer.MasksB
/-! ξ, ρ' and K are hidden: ρ, the streams of ExpandS and the seeds of the calls are fresh. -/
namespace MlDsa.Signer.Sd.Mk
open Skel Skel.Q Skel.Dist Classical
open Problems (Y Rho bytesOf draws tab)
open Orc (octets chunk)
variable {P : Type} {G : Reg XQ Y}

section
variable {α₁ α₂ α₃ α₄ α₅ α₆ α₇ : Type}
theorem comm3 (d : Dist α₁) (e₁ : Dist α₂) (e₂ : Dist α₃) (e₃ : Dist α₄) (f : α₁ → α₂ → α₃ → α₄ → Rat) :
    (d.E fun x => e₁.E fun a => e₂.E fun b => e₃.E fun c => f x a b c) =
      e₁.E fun a => e₂.E fun b => e₃.E fun c => d.E fun x => f x a b c :=
  (E_comm d e₁ _).trans (E_congr _ fun _ => (E_comm d e₂ _).trans (E_congr _ fun _ => E_comm d e₃ _))
theorem shuffle (d₁ : Dist α₁) (d₂ : Dist α₂) (d₃ : Dist α₃) (d₄ : Dist α₄) (d₅ : Dist α₅) (d₆ : Dist α₆) (d₇ : Dist α₇)
    (f : α₁ → α₂ → α₃ → α₄ → α₅ → α₆ → α₇ → Rat) :
    (d₁.E fun a => d₂.E fun b => d₃.E fun c => d₄.E fun d => d₅.E fun e => d₆.E fun g => d₇.E fun h => f a b c d e g h) =
      d₂.E fun b => d₅.E fun e => d₆.E fun g => d₇.E fun h => d₁.E fun a => d₃.E fun c => d₄.E fun d => f a b c d e g h :=
  (E_comm d₁ d₂ _).trans (E_congr _ fun _ => (E_congr _ fun _ =>
    (E_congr _ fun _ => comm3 d₄ d₅ d₆ d₇ _).trans (comm3 d₃ d₅ d₆ d₇ _)).trans (comm3 d₁ d₅ d₆ d₇ _))
theorem supp_atoms {d : Dist α₁} {x : α₁} (h : d.Supp x) : x ∈ d.atoms.map Prod.fst := by
  obtain ⟨w, hw, _⟩ := h
  exact List.mem_map.2 ⟨_, hw, rfl⟩
end

theorem hop_keys (enc : P → Bytes) (inj : ∀ p p', enc p = enc p' → p = p') (long : ∀ p, 96 ≤ (enc p).length) {u : List P}
    (hu : u.Nodup) (all : ∀ p, p ∈ u) (B : Rho → List Bytes → QP G (MQ P) MA Bool) {q s m : Nat}
    (hq : ∀ ρ ss, (B ρ ss).Budget MQ.isXof 0 q) (hs : ∀ ρ ss, (B ρ ss).Budget (fun _ => 0) 1 s)
    (hm : ∀ ρ ss, (B ρ ss).Budget MQ.isNext 0 m) {e : Rat} (he : 0 < e) :
    val (FinSum.univ Y) [] (seeded enc B) ≤ (1 + e) * ((visLaw u).E (fun d => val (FinSum.univ Y) []
      (served (fun _ p => .ret (d.2.2 p)) mskS (B (rhoOf d.1) (tab 15 d.2.1)))) + (q + 70 * m : Nat) * (1 / 2 ^ 256)) +
      (1 + e⁻¹) * (4 * s * s * (1 / 2 ^ 256)) + 0 := by
  refine hide_val fullY hid_mass (vis_mass u) (u := tblB enc u) he (hid_point long)
    (fun _ => served_cl (fun _ _ => by exact trivial) mskS_budget (hq _ _) (hm _ _)) (fun _ => served_q (hs _ _))
    (((octets 32).atoms.map Prod.fst).flatMap (fun ξ => (List.range 2).map fun i => (.shake256, ξ ++ [8, 7], i)) ++
      (((octets 64).atoms.map Prod.fst).flatMap (fun b => (List.range 15).flatMap fun r => (List.range 8).map fun i =>
        (.shake256, b ++ [r, 0], i)) ++ ((octets 32).atoms.map Prod.fst).flatMap fun K => u.map fun p => hpt (K ++ enc p)))
    fun zs hn hz => ?_
  generalize hμ : tabs (FinSum.univ Y) G.y0 zs = μ
  have s0 : μ.E (fun h => ev h ind (seeded enc B) G.v0) = (octets 32).E fun ξ => μ.E fun h =>
      ev h ind ((QP.ofProg (seedsOf ξ)).bind fun x => served (preK enc x.2.1) mskS (B x.1 x.2.2)) G.v0 :=
    (E_congr _ fun h => Orc.unifT_bytes 32 fun ξ =>
      ev h ind ((QP.ofProg (seedsOf ξ)).bind fun x => served (preK enc x.2.1) mskS (B x.1 x.2.2)) G.v0).trans (E_comm _ _ _)
  have s1 : ∀ ξ, (octets 32).Supp ξ → ∀ F, μ.E F = (octets 32).E fun a => (octets 64).E fun b => (octets 32).E fun K =>
      μ.E fun h => F (over (tbl1 ξ (a ++ (b ++ K))) h) := fun ξ hξ F => by
    subst hμ
    refine (again_chunks G.y0 hn 2 (fun i => ((.shake256, ξ ++ [8, 7], i) : XQ)) (fun i hi => hz _ (List.mem_append_left _
      (List.mem_flatMap.2 ⟨ξ, supp_atoms hξ, List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩⟩))) F).trans ?_
    exact (Orc.iid_add _ 32 96 fun x => (tabs (FinSum.univ Y) G.y0 zs).E fun h => F (over (tbl1 ξ x) h)).trans
      (E_congr _ fun a => Orc.iid_add _ 64 32 fun x => (tabs (FinSum.univ Y) G.y0 zs).E fun h => F (over (tbl1 ξ (a ++ x)) h))
  have s2 : ∀ b, (octets 64).Supp b → ∀ F, μ.E F = (draws (octets 512) [] 15).E fun W => μ.E fun h => F (over (tbl2 b W) h) :=
    fun b hb F => by
      subst hμ
      exact layer' _ (fun r w => (List.range 8).map fun i => (((.shake256, b ++ [r, 0], i) : XQ), chunk w i)) List.nodup_range
        (fun r hr F => again_chunks G.y0 hn 8 (fun i => ((.shake256, b ++ [r, 0], i) : XQ)) (fun i hi => hz _
          (List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨b, supp_atoms hb, List.mem_flatMap.2
            ⟨r, hr, List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩⟩⟩)))) F) F
  have s3 : ∀ K, (octets 32).Supp K → ∀ F, μ.E F = (seedLaw u).E fun Φ => μ.E fun h => F (over (tbl3 enc u K Φ) h) :=
    fun K hK F => by
      subst hμ
      exact layer' _ (fun p y => [(hpt (K ++ enc p), y)]) hu (fun p hp F => layer_one' fullY G.y0 hn (hz _
        (List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨K, supp_atoms hK, List.mem_map.2 ⟨p, hp, rfl⟩⟩)))) F) F
  rw [s0, Rat.add_zero]
  simp only [visLaw, hidLaw, E_bind, E_map]
  rw [← shuffle]
  refine E_mono_supp fun ξ hξ => ?_
  rw [s1 ξ hξ]
  refine E_mono_supp fun a ha => E_mono_supp fun b hb => E_mono_supp fun K hK => ?_
  rw [s2 b hb]
  refine E_mono_supp fun W hW => ?_
  rw [s3 K hK]
  refine E_mono _ fun Φ => E_mono _ fun h => ?_
  rw [← over_append, ← over_append, List.append_assoc]
  show ev (over (tblB enc u (ξ, b, K) (a, W, Φ)) h) _ _ _ ≤ _
  have at' : ∀ x y, (x, y) ∈ tblB enc u (ξ, b, K) (a, W, Φ) → over (tblB enc u (ξ, b, K) (a, W, Φ)) h x = y := fun x y m =>
    over_mem m (fun _ m' => tblB_one inj long (Orc.octets_supp hξ).1 (Orc.octets_supp hb).1 (Orc.octets_supp hK).1 m m') h
  rw [ev_ofProg_bind, pv_of_gives _ (seeds_gives ha hb hK (Orc.draws_supp hW).1
    (fun i hi => at' _ _ (mem_tblB.2 (.inl ⟨i, hi, rfl⟩))) fun r hr i hi => at' _ _ (mem_tblB.2 (.inr (.inl ⟨r, hr, i, hi, rfl⟩))))]
  refine served_le _ Eq (fun i p g g' hg => ?_) (fun b b' j g r _ => by subst r; exact Rat.le_refl) _ _
  exact hg _ _ (at' _ _ (mem_tblB.2 (.inr (.inr ⟨p, all p, rfl⟩))))
end MlDsa.Signer.Sd.Mk
