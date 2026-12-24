import Moulin.Proof.Gauss.Top.RowSide
import MoulinHelped.Counted.Proof.Programs.Port
import MoulinHelped.Proof.ByteReduced
import MoulinHelped.Proof.RealXSafe
import MoulinHelped.Proof.RealXSteps
open Shared.Gauss MoulinMajority.IdealSigner MoulinMajority.Reduction
noncomputable section
namespace MoulinHelped.Counted.Programs
open Classical Shared.Games Moulin.Proof MoulinHelped Common MoulinHelped.Byte MoulinHelped.Linking
open Common (Layer Sends onBelow)
open Common.Hop (tools)
open Common.Hop (calls_add calls_le calls_one)
open Moulin.Proof.Box (X)
variable {G : Setup} {α β : Type} {k : Kit G} {A : ByteAdversary G α} {M : ℕ}

theorem sends_more {I Q : Type} {R : Q → Type} {o : Q → Bool} {B : I → Prog Q R β} {n n' : ℕ} (h : Sends o B n) (e : n ≤ n') :
    Sends o B n' := fun i => Law.calls_mono (h i) e
theorem sends_by {I Q I' Q' α' : Type} {R : Q → Type} {R' : Q' → Type} {L : Layer I R β I' R' α'} {o o' Inv m c}
    (p : L.Profile o o' c) (s : L.Steps o (onBelow (!o' ·)) Inv m) {B N} (h : Sends o B N) : Sends o' (L.run B) (m * (N + 2)) :=
  (tools.passes _ _ _ _ _ _ _ _ L o o' c p).2.1 B _ ((tools.owns _ _ _ _ _ _ _ _ L o _ B N h).1 Inv m s)
theorem low_isOra : Beneath.isOra (G := G) = Low.isOra := by
  funext x
  rcases x with (((_ | _ | _ | _ | (_ | _ | _ | _ | _ | _ | _)) | _ | _ | _ | _) | x)
  all_goals first | rfl | (cases x <;> rfl)
theorem sends_vault (hk : k.Ok) (hM : Sends ByteMove.isOra A M) : Sends Vault.isOra ((wire k α).run A) (2 ^ 13 * (M + 2)) :=
  (tools.passes _ _ _ _ _ _ _ _ (wire k α) ByteMove.isOra Vault.isOra (2 * ·) (wire_profile k α)).2.1 A _ (Count.wire_own_msgs k hk A M hM)
theorem sends_low (ideal : Bool) (hk : k.Ok) (hM : Sends ByteMove.isOra A M) :
    Sends Beneath.isOra ((vault ideal (Party G → Bytes) α).run ((wire k α).run A)) (2 ^ 29 * (M + 2)) :=
  low_isOra (G := G) ▸ Count.low_sends ideal k hk A M hM
theorem sends_relay (hk : k.Ok) (hM : Sends ByteMove.isOra A M) :
    Sends Beneath.isOra ((vault true (Party G → Bytes) α).run ((wire k α).run A)) (2 ^ 19 * (M + 2)) := by
  have s : ((wire k α).comp (vault true (Party G → Bytes) α)).Steps ByteMove.isOra (onBelow (!Low.isOra ·)) (fun s => Count.Inv s.1) (2 ^ 19) := by
    refine ⟨fun _ _ m => (nomatch m), fun x s o i => Law.spends_map.2 ?_, fun _ _ _ => trivial⟩
    refine spends_serve_inner (vault true _ α) _ Count.weight
      (fun y t => Law.calls_map.2 (Count.calls_via_inl _ _ _ (Count.vault_calls true y))) s.2
      (Count.wspends_via Count.weight ((Count.answer_costs hk.1 x o s.1 i).weigh Count.weight 1 1 (2 ^ 16) (fun v o => ?_) (fun v _ e => ?_)
        (fun v l e h => ?_) (by norm_num)))
    · cases v <;> first | exact le_rfl | cases o
    · cases v <;> first | exact le_rfl | cases e
    · have := Count.partners_le h.1 l.party; obtain ⟨h1, -, h3, h4⟩ := h
      rw [List.length_append] at h1
      cases v <;> cases e <;> simp only [Count.weight, List.length_append] <;> omega
  have p := (tools.passes _ _ _ _ _ _ _ _ _ _ _ _ (wire_profile k α)).2.2 _ _ _ _ _ _ _ (vault_profile (G := G) true (Party G → Bytes) α)
  rw [low_isOra, ← tools.composes]
  exact (tools.passes _ _ _ _ _ _ _ _ _ _ _ _ p).2.1 A _ ((tools.owns _ _ _ _ _ _ _ _ _ _ _ A M hM).1 _ _ s)
theorem sends_sec (last : α → State G → Box.X Bool) (hk : k.Ok) (hM : Sends ByteMove.isOra A M) :
    Sends Sec.isOra ((core last).run ((vault false (Party G → Bytes) α).run ((wire k α).run A))) (2 ^ 30 * (M + 2)) :=
  sends_more (sends_by (core_profile last) (Count.core_steps_msgs last) (Count.low_sends false k hk A M hM)) (by omega)
theorem sends_safe {B : (Party G → Bytes) → Prog (SecretCall G) SecretCall.Reply Bool} (h : Sends Sec.isOra B (2 ^ 30 * (M + 2))) :
    Sends (fun _ => false) ((safe k false).run B) (2 ^ 31 * (M + 2)) := by
  generalize e : 2 ^ 30 * (M + 2) = N at h
  have u : Sends (fun _ => false) ((safe k false).run B) (1 * (N + 2)) := sends_by (ByteMove.safe_profile1 k) (ByteMove.safe_moves k) h
  exact sends_more u (by omega)
theorem sends_ring (last : α → State G → Box.X Bool) (hk : k.Ok) (hM : Sends ByteMove.isOra A M) : Sends (fun _ => false)
    ((safe k false).run ((core last).run ((vault false (Party G → Bytes) α).run ((wire k α).run A)))) (2 ^ 31 * (M + 2)) :=
  sends_safe (sends_sec last hk hM)

theorem none_safely (x : SecretCall G) : Law.Calls Sum.isLeft (safely x) 0 := ⟨le_rfl, fun _ => trivial⟩
theorem none_mapM {ι γ : Type} {f : ι → Low G γ} (h : ∀ i, Law.Calls Sum.isLeft (f i) 0) (L : List ι) :
    Law.Calls Sum.isLeft (L.mapM f) 0 := Count.calls_mapM h L
theorem none_arc (l : Link G) (o i j : Party G) : Law.Calls Sum.isLeft (l.streamsFor o i j) 0 := by
  unfold Link.streamsFor
  refine calls_add (m := 0) (none_mapM (fun u => Count.calls_two (n := 0) (m := 0) _ ?_ ?_) _) (fun _ => trivial)
  all_goals
    dsimp only
    split_ifs
    exacts [none_safely _, none_safely _, trivial]
theorem none_seeds (ideal : Bool) (l : Link G) (L : List ℕ) (d : ℕ → Pair) : Law.Calls Sum.isLeft (l.discloseSeeds ideal L d) 0 :=
  Law.calls_map.2 (none_mapM (fun _ => by exact none_safely _) L)
theorem none_pads (ideal : Bool) (l : Link G) : Law.Calls Sum.isLeft (l.pads ideal) 0 :=
  Law.calls_map.2 (none_mapM (fun _ => Count.calls_two (n := 0) (m := 0) _ (none_safely _) (none_safely _)) _)
theorem none_repad (ideal : Bool) (l : Link G) : Law.Calls Sum.isLeft (l.repad ideal) 0 :=
  have s (y j) : Law.Calls Sum.isLeft (l.signed y j) 0 := Count.calls_two (n := 0) (m := 0) _ (none_safely _) (none_safely _)
  Law.calls_map.2 (none_mapM (fun j => calls_add (m := 0) (s _ j) fun _ => Law.calls_map.2 (by split_ifs; exacts [s _ j, trivial])) _)
theorem vault_moves (ideal : Bool) (x : Vault G) : Law.Calls Sum.isLeft (x.answer ideal) 1 := by
  cases x with
  | ora z => exact Count.one_bare _
  | count => exact Law.calls_map.2 (Count.one_bare _)
  | look => exact Law.calls_map.2 (Count.one_bare _)
  | start j t => exact Count.one_bare _
  | sign c ts msg => exact Count.one_bare _
  | peek c r => exact Count.one_bare _
  | owed l => exact Law.calls_mono (none_repad ..) (Nat.zero_le _)
  | fastSign l c ts msg => exact calls_le (n := 0) (m := 1) (none_pads ..) (fun _ => by exact Count.one_bare _) le_rfl
  | sec y free => exact Count.one_safely _
  | step l r p =>
    show Law.Calls _ (l.runBelow.elim _ _) _
    rcases l.runBelow with e | e
    · refine calls_le (n := 0) (m := 1) (none_mapM (fun j => Count.calls_two (n := 0) (m := 0) _ (none_arc ..) (none_arc ..)) _)
        (fun _ => ?_) le_rfl
      have u := none_mapM (fun y : ℕ × ℕ => none_safely (G := G) (.dither y.1 (l.dither y.2) l.task.roundingRow)) l.seeds.zipIdx
      dsimp only
      split_ifs
      · exact calls_le (m := 1) u (fun _ => calls_le (n := 0) (m := 1) (none_safely _) (fun _ => by exact Count.one_bare _) le_rfl) le_rfl
      · exact calls_le (m := 1) u (fun _ => by exact Count.one_bare _) le_rfl
      · exact calls_le (n := 0) (m := 1) trivial (fun _ => calls_le (n := 0) (m := 1) (none_safely _) (fun _ => by exact Count.one_bare _) le_rfl) le_rfl
      · exact Count.one_bare _
    · dsimp only [Sum.elim_inr]
      split_ifs
      exacts [calls_le (n := 0) (m := 1) (none_pads ..) (fun _ => by exact Count.one_bare _) le_rfl, Count.one_bare _]
  | abort l =>
    show Law.Calls _ (match l.runBelow with | .inl e => _ | _ => _) _
    rcases l.runBelow with e | e
    · refine calls_add (m := 0) (Count.one_bare _) fun y => ?_
      rcases y with _ | _ | _ | ⟨keys, d⟩ <;> try trivial
      exact Count.calls_two (n := 0) (m := 0) _ (none_seeds ..) (Law.calls_map.2 (none_mapM (fun _ => by exact none_safely _) _))
    · trivial
  | audit l b => exact Law.calls_mono (none_seeds ..) (Nat.zero_le _)
theorem wspends_calls {Q : Type} {R : Q → Type} {c : Q → Bool} {p : Prog Q R β} {n : ℕ} (h : Law.Calls c p n) :
    WSpends (fun x => (c x).toNat) p n fun _ _ => True := by
  induction p generalizing n with
  | ret => trivial
  | draw q g ih => exact fun b hb => ih b (h b hb)
  | ask x g ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem relay_once (y : StepCall G ⊕ SecretCall G) (t : HiddenStore G) :
    Law.Calls (onBelow fun m => !Move.isOra m) ((relay k α).host y t) y.isLeft.toNat := by
  rcases y with (b | x)
  · rcases b with (m | _ | _ | _ | _) <;> exact ⟨Bool.toNat_le _, fun _ => trivial⟩
  · exact Count.calls_side _ _
theorem lower_steps : ((vault (G := G) true (Party G → Bytes) α).comp (relay k α)).Steps Vault.isOra
    (onBelow (!Move.isOra ·)) (fun _ => True) 1 :=
  ⟨fun _ _ _ => trivial, fun x s _ _ => Law.spends_map.2 (spends_serve_inner (relay k α) _ _ relay_once s.2 (P := fun _ => True)
    (ByteMove.wspends_map _ (Count.wspends_via _ (wspends_calls (vault_moves true x))))), fun _ _ _ => trivial⟩
theorem sends_move (hk : k.Ok) (hM : Sends ByteMove.isOra A M) :
    Sends Move.isOra ((relay k α).run ((vault true (Party G → Bytes) α).run ((wire k α).run A))) (2 ^ 14 * (M + 2)) := by
  have p := (tools.passes _ _ _ _ _ _ _ _ _ _ _ _ (vault_profile (G := G) true (Party G → Bytes) α)).2.2 _ _ _ _ _ _ _ (relay_profile k α)
  rw [← tools.composes]
  exact sends_more (sends_by p lower_steps (sends_vault hk hM)) (by omega)

variable {B : Adversary G Win} {D : MoulinMajority.IdealSigner.Caller}
theorem sends_box (h : Sends Move.isOra B (2 ^ 14 * (M + 2))) : Sends MoulinMajority.IdealSigner.Call.isOra ((simulator G).run B) (2 ^ 20 * (M + 2)) :=
  sends_more (Top.sends_on tools reads_sim
    (steps_sim (A := 0) (B := 1) (w := 32) (fun _ => le_of_eq rfl) (fun x _ => Bool.toNat_le _) (by norm_num)) h) (by omega)
theorem sends_one (C κ) (h : Sends MoulinMajority.IdealSigner.Call.isOra D (2 ^ 20 * (M + 2))) :
    Sends MoulinMajority.IdealSigner.Call.isOra ((oneKey C κ).run D) (2 ^ 21 * (M + 2)) :=
  sends_more (Top.sends_on tools (reads_one C κ) ((MoulinMajority.Reduction.profiles C).1 κ).2.2 h) (by omega)
theorem sends_ask (C) (h : Sends MoulinMajority.IdealSigner.Call.isOra D (2 ^ 21 * (M + 2))) :
    Sends Ask.isOra ((keyFree C).run D) (2 ^ 22 * (M + 2)) :=
  sends_more (Top.sends_on tools (reads_core C) (MoulinMajority.Reduction.profiles C).2.2.2.1 h) (by omega)
end MoulinHelped.Counted.Programs
