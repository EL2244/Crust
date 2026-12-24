import Moulin.IdealSigner.Proof.Released.Keeps
import Moulin.IdealSigner.Proof.Cheap
/-! # The solvers for late approval are cheap, and lead to the standard's game -/
noncomputable section
namespace Moulin.IdealSigner.Released
open Common Classical Function
open Common.Hop (spends_of leaves_bind calls_add)
variable (C : Caps)

theorem light {β : Type} [Nonempty β] (last : Output → Instance → State × Table → Code β)
    (h : ∀ c o i u, Law.Calls c (last o i u) 64) : Light C last := by
  refine Hop.reduces_layer _ _ _ _ _ _ _ _ _ (reduction C last) _ _ _ _ reading _ (max · 1) (fun u => Sound C u.1.1 u.2.1) 64 1
    ⟨?host, ?weigh⟩ ⟨fun i => spends_of (fun _ _ => trivial) fun _ => sound_empty .., fun x u _ hu => spends_of
      (Shared.Gauss.Core.calls_map _ (Law.calls_mono (Second.calls_simulate C _ _ _ x _) (by omega)))
      (leaves_bind (Second.sound C _ _ x _ hu) fun _ h => h), fun o u _ => h _ _ _ _⟩
    (fun u hu => hu.few.trans (by exact_mod_cast Nat.mul_le_mul_left 16 hu.cap)) ⟨?flat, fun z => by cases z <;> simp [reduction]⟩
    (Hop.small_of_kinds [Out, Mat, Weights] (by simp only [List.forall_mem_cons]; exact ⟨inferInstance, inferInstance, inferInstance, nofun⟩) ?small)
    (Hop.small_const Out) (.inr (.inr ⟨?forwards, le_rfl⟩))
  case host =>
    rintro u ((y | r | ⟨s, d⟩) | _ | _ | _ | _ | _ | _ | _ | _) hx <;> (try cases hx) <;> obtain ⟨⟨i, sd⟩, ⟨σ, T⟩, D⟩ := (u : Kept)
    · simp only [reduction, simulate, IdealSigner.simulate, reading, Functor.map_map]; rfl
    · simp only [reduction, simulate, IdealSigner.simulate, reading]; split_ifs <;> rfl
    · rfl
  case weigh =>
    rintro ⟨d, T⟩ ((y | r | ⟨s, w⟩) | _ | _ | _ | _ | _ | _ | _ | _) k hx <;> try cases hx
    · simp only [reading, Table.read]; cases T y; exacts [⟨rfl, le_max_left .., fun _ => trivial⟩, trivial]
    · simp only [reading]; split_ifs; exacts [trivial, ⟨by omega, fun _ => trivial⟩]
    · exact ⟨by omega, fun _ => trivial⟩
  case flat => rintro (_ | _ | _) <;> exact ⟨inferInstanceAs (Fintype (_ → _)), inferInstanceAs (Nonempty (_ → _)), rfl⟩
  case small => rintro ((_ | _ | _) | _ | _ | _ | _ | _ | _ | _ | _) hx <;> (try cases hx) <;> simp
  case forwards =>
    rintro ((y | r | ⟨s, d⟩) | _ | _ | _ | _ | _ | _ | _ | _) u hx <;> (try cases hx) <;> obtain ⟨⟨i, sd⟩, ⟨σ, T⟩, D⟩ := (u : Kept)
    · simp only [reduction, simulate, IdealSigner.simulate, Table.read]; cases T y; exacts [.inr ⟨.inl y, rfl, rfl, rfl⟩, .inl ⟨_, rfl⟩]
    · simp only [reduction, simulate, IdealSigner.simulate]; split_ifs; exacts [.inl ⟨_, rfl⟩, .inr ⟨.inr (.expandA r), rfl, rfl, rfl⟩]
    · exact .inr ⟨.inr (.weights s d), rfl, rfl, rfl⟩
theorem cheap : Cheap := fun C => by
  refine ⟨light C _ fun _ _ _ _ => trivial, light C _ fun _ _ _ _ => trivial,
    light C _ fun c o i u => Law.calls_mono (calls_unwritten c o i u) (by omega), light C _ fun c o i u => ?_⟩
  unfold lastTarget; split
  exacts [Shared.Gauss.Core.calls_map _ (Law.calls_mono (Shared.Gauss.Core.calls_recompute (calls_read c _) ..) (by omega)), trivial]
open LowBits in
theorem toStock_holds (A : Adversary) (pre S N L) (h : 814 ≤ L) (h' : L ≤ 2 ^ 64) : toForgery C A ≤ toStock C A pre S N L := by
  have up (B) : World.rom.nma65 true B ≤ World.rom.euf65 false L (LowBits.reduce .rom pre S N (silent .rom B)) +
      (1 / 2 ^ 200 + cone N + N / 2 ^ 512) :=
    (Common.LowBits.Main.keyOnly .rom true Stock.key L B).trans_le ((Common.LowBits.Main.forStockKeys L h h').1 pre S N _).1
  have a := up ((forger C).run A)
  have b := up (KeyOnly.signWith .rom pre (2 ^ 17) ((finder C).run A))
  have c := KeyOnly.recovered_key_forges.1 Stock.key pre (2 ^ 17) ((finder C).run A) short_key
  have d := KeyOnly.stock_signer_answers.2 pre
  unfold toForgery toStock
  unfold World.nma65 at a b ⊢
  generalize (2 : ℝ) ^ 512 = u at *; generalize 1 / (2 : ℝ) ^ 171 = u' at *; generalize (2 ^ 17 : ℕ) = K at *
  linarith
end Moulin.IdealSigner.Released
