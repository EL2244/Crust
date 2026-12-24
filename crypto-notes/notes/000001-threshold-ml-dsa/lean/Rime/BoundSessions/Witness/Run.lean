import Rime.BoundSessions.Witness.CarryAll
import Rime.BoundSessions.Witness.Sess
import Rime.BoundSessions.Witness.Sessions.Run
open Shared.Games.Lifted.OneH.Live
namespace Rime.BoundSessions.Live
export Rime.Live (Goes Play Sign.fixed_via Sign.hash Sign.mem_ev ev_mem group0 lead_some mem_honest mem_map script toyScheme_binds vk0)
end Rime.BoundSessions.Live
namespace Rime.BoundSessions.Model

end Rime.BoundSessions.Model
namespace Rime.BoundSessions.Model
export Rime.Model (Tests setting Log counting)
export Rime (Witness.wired)
end Rime.BoundSessions.Model
namespace Rime.BoundSessions.Model.Wit
export Rime.Witness (Rowed W0 at' counts ev_point group0 hinted mem_honest mu out rowed vk0 wired)
end Rime.BoundSessions.Model.Wit
namespace Rime.BoundSessions.Model.Wit

end Rime.BoundSessions.Model.Wit
namespace Rime.BoundSessions.Bound
export Rime.Bound (map_map one)
end Rime.BoundSessions.Bound
noncomputable section
namespace Rime.BoundSessions.Model.Wit
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.BoundSessions.Live
open Shared.Games.Lifted (fixed_map)
open Shared.Games.Lifted.OneH.Live (Path path_bind path_map)
open Shared.Games.Roster.Core.Wit (path_iff path_map_iff chance_pos tally_in tally_out)
open Rime.Live.Sign (chal byte msgOf)
open Rime.Live.Sign.M (F)
variable {ρ : Row} {C : Finset (Fin ρ.n)} {h : Fin ρ.n} {x : Tests}
abbrev Go (x : Tests) := Goes (τ0 C h) (answer (W := W0 C h) x)
def asMove {W : World ρ.n} (c : Act ρ W) (m : ℕ) : (y : Move ρ W) × y.Reply := ⟨.request m c.y, c.o⟩
export Rime.Witness (at' out)
def now (K : ℕ → Store ρ (W0 C h)) (L : Log ρ (W0 C h)) : State ρ (W0 C h) := { keyState C h (F ρ) with kept := K, log := L }
theorem go_act {i K L} {c : Act ρ (W0 C h)} {k l s} (hi : i ∉ C) (e : Step i (K (at' C i)) c k)
    (t : Go x (now (update K (at' C i) k) (c.notes i ++ L)) l s) : Go x (now (h := h) K L) (asMove c (at' C i) :: l) s := by
  refine .cons ?_ t
  have p : (now (h := h) K L).processes[at' C i]? = _ := _root_.Rime.BoundSessions.Model.Wit.proc0 hi
  have v (z) : fixed (τ0 C h) ((_root_.Rime.BoundSessions.Model.Wit.held0 C h (F ρ) i).answer (T := signer ρ _) z) = PMF.pure (hand z) := by
    rcases z with z | z | z | z <;> rfl
  change _ ∈ (fixed (τ0 C h) (answer x (.request (at' C i) c.y) (now K L))).support
  simp only [answer, p, fixed_map, Sign.fixed_via _ v]
  exact (PMF.mem_support_map_iff _ _ _).2 ⟨_, e, rfl⟩
theorem go_phase {c : Act ρ (W0 C h)} {k k'} (ms : List (Fin ρ.n)) (n : ms.Nodup) (e : ∀ i ∈ ms, i ∉ C ∧ Step i k c k') (K L)
    (hK : ∀ i ∈ ms, K (at' C i) = k) : ∃ K', Go x (now K L) (ms.map fun i => asMove c (at' C i)) (now K' (ms.reverse.flatMap c.notes ++ L)) ∧
      (∀ i ∈ ms, K' (at' C i) = k') ∧ ∀ m, (∀ i ∈ ms, m ≠ at' C i) → K' m = K m := by
  induction ms generalizing K L with
  | nil => exact ⟨K, .nil _, by simp, fun _ _ => rfl⟩
  | cons i ms ih =>
    obtain ⟨hi, n⟩ := List.nodup_cons.1 n
    have a := e i List.mem_cons_self
    have ne (j) (hj : j ∈ ms) : at' C i ≠ at' C j := fun q =>
      hi ((List.idxOf_inj (mem_honest.2 a.1)).1 q ▸ hj)
    obtain ⟨K', g, b, d⟩ := ih n (fun j hj => e j (List.mem_cons_of_mem _ hj)) (update K (at' C i) k') (c.notes i ++ L) fun j hj => by
      rw [update_of_ne (ne j hj).symm]; exact hK j (List.mem_cons_of_mem _ hj)
    refine ⟨K', go_act a.1 (hK i List.mem_cons_self ▸ a.2) (by simpa using g), fun j hj => ?_, fun m q => ?_⟩
    · rcases List.mem_cons.1 hj with rfl | hj
      · rw [d _ ne, update_self]
      · exact b j hj
    · rw [d m fun j hj => q j (List.mem_cons_of_mem _ hj), update_of_ne (q i List.mem_cons_self)]

section
variable {W : World ρ.n} {Φ : _root_.Rime.BoundSessions.Model.Face (signer ρ W)} {g : (z : Φ.Z) → Φ.V z} {α : Type}
theorem sender_calls (l : Moves ρ W) (f : Live.Play (Replies Φ) → α) : (f <$> script (sent Φ l)).Calls Sum.isLeft 0 := by
  induction l generalizing f with
  | nil => trivial
  | cons c l ih => exact ⟨le_rfl, fun o => by
      show Prog.Calls _ (f <$> (⟨.inr c.1, o⟩ :: ·) <$> script (sent Φ l)) _
      rw [Bound.map_map]; exact ih _⟩
theorem sender_path {σ : Type} {H : (y : Φ.O ⊕ Move ρ W) → σ → Prog Φ.Z Φ.V (Replies Φ y × σ)} {l s s'} (a b : α) (i)
    (e : Goes g H s (sent Φ l) s') : Lifted.OneH.Live.Path g ((sender Φ l a b i).serve H s) (a, s') := by
  rw [sender, serve_map]
  exact path_map_iff.2 ⟨_, path_iff.2 e.mem, by simp⟩
theorem goes_host {s l s'} (e : Goes g (fun m s => (answer x m s).via Φ.text) s l s') : Goes g (host x Φ) s (sent Φ l) s' := by
  induction e with
  | nil s => exact .nil s
  | cons m _ ih => exact .cons m ih
end
variable (hρ : Rowed ρ) {Φ : _root_.Rime.BoundSessions.Model.Face (signer ρ (W0 C h))} {g : (z : Φ.Z) → Φ.V z} (fo : Follows Φ (τ0 C h) g)
include hρ fo
theorem face_goes {l K L} (e : Go x (keyState C h _) l (now K L)) :
    Goes g (fun m s => (answer x m s).via Φ.text) (st0 C h _) (keyPlay C h _ ++ l) (now K L) ∧ ∀ k least E f b,
      ¬ Whole.Half f.1.recoveryData.publicValues.rho → Lifted.OneH.Live.Path (τ0 C h) (tested k least E f (now K L)) b → Lifted.OneH.Live.Path g ((tested k least E f (now K L)).via Φ.text) b :=
  fo.moves _ x _ _ first_path ((goes_key x (hρ.fit C h)).append e) fun a m => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 m; exact _root_.Rime.BoundSessions.Model.Wit.plain_zero
omit hρ fo in
theorem tested_path {K L k least} {E : Event ρ (W0 C h)} {b y z η n} (d : Strong.sigDecode y = some ⟨List.replicate 48 (byte b), z, η⟩)
    (s : size (centred z) ≤ 1) (hE : E (now K L) (group0 C h _) (out C h b y) (mu b ++ w1Encode (hinted η)))
    (w : Within k least (now K L)) (q : n ≤ k.qH) : Lifted.OneH.Live.Path (τ0 C h) (tested k least E (out C h b y, n) (now K L)) true := by
  have c := check' (C := C) (h := h) (F := F ρ) (sess := sess) (fips := Sign.hash)
  have k0 : (group0 C h (F ρ)).pk = ⟨0, 0, 0⟩ := by
    simp only [Group.pk, Group.key, group0, sum_const_zero, PK.mk.injEq, true_and]; funext i; simp [high_form, modpm]
  refine path_bind (a := some (group0 C h _)) (path_iff.2 (c ▸ ev_mem _ _)) (path_bind (path_iff.2 (Sign.mem_ev ?_))
    (decide_eq_true ⟨Nat.zero_lt_succ _, ⟨_, rfl, hE⟩, w, q⟩))
  rw [k0]; exact ev_point _ _ (fun _ => rfl) _ b d s
theorem reach_pos {l K L least} {E : Event ρ (W0 C h)} {b y z η} (e : Go x (keyState C h _) l (now K L))
    (d : Strong.sigDecode y = some ⟨List.replicate 48 (byte b), z, η⟩)
    (s : size (centred z) ≤ 1) (hE : E (now K L) (group0 C h _) (out C h b y) (mu b ++ w1Encode (hinted η)))
    (w : Within (counts ρ) least (now K L)) : 0 < eventChance x Φ (counts ρ) least E (player Φ (keyPlay C h _ ++ l) (out C h b y)) := by
  obtain ⟨a, t⟩ := face_goes hρ fo e
  obtain ⟨n, p⟩ := tally_in (c := Sum.isLeft) (sender_path (out C h b y) _ (vk0 C h _) (goes_host a)) 0
  have := (tally_out p).2 0 (sender_calls _ _)
  exact chance_pos fo.support ⟨_, _, fo.first _ first_path, p, t _ _ _ _ _ _root_.Rime.BoundSessions.Model.Wit.plain_zero (tested_path d s hE w (by show n ≤ 1; omega))⟩
omit hρ fo
theorem each_of {P : ∀ (ρ : Row) (W : World ρ.n), _root_.Rime.BoundSessions.Model.Face (signer ρ W) → Tests → Prop} (e : ∀ ρ, Rowed ρ → ∀ C h, #C < ρ.t → h ∉ C →
    ∀ (Φ : _root_.Rime.BoundSessions.Model.Face (signer ρ (W0 C h))) g, Follows Φ (τ0 C h) g → ∀ x, P ρ _ Φ x) : InToyWorlds P := by
  intro ρ m C h few hh
  have hρ := rowed ρ m
  have n : ρ.n ≤ 99 := (hρ.fit C h).few
  obtain ⟨a, b⟩ := carries ρ hρ.listed (W0 C h) (τ0 C h) (toyTable_support _ _ _ sess_support) (fun _ => rfl)
    fun | .f y => _root_.Rime.BoundSessions.Model.Wit.plain_hash y | .h _ | .a _ | .s _ => id
  obtain ⟨D, s, -, d⟩ := exists_subsuperset_card_eq (subset_univ C) (Nat.le_sub_one_of_lt few) (by have := (hρ.fit C h).le; simp at this ⊢; omega)
  obtain ⟨ld, q⟩ := lead_some (G := setting ρ (W0 C h)) (hρ.fit C h).one (hρ.fit C h).le ⟨D, d⟩
  refine ⟨W0 C h, rfl, rfl, toyScheme_binds, fun _ _ => rfl,
    ⟨⟨D, d⟩, ld, hh, s, q, by show 99 ≤ _; norm_num, fun x c m rnd s e => by cases e; exact decide_eq_true rfl⟩,
    ⟨n, ?_, ?_, ?_, ?_⟩, wired, a.elim (e ρ hρ C h few hh _), fun w q =>
      ⟨fun o => ((b w q).1 o).elim (e ρ hρ C h few hh _), (b w q).2.elim (e ρ hρ C h few hh _)⟩⟩ <;> have := hρ.five <;> simp [counts] <;> omega
end Rime.BoundSessions.Model.Wit
