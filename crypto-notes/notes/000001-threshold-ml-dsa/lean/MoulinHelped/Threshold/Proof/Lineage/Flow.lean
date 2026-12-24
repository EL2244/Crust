import MoulinHelped.Proof.RealNSame
open MoulinMajority
noncomputable section
namespace MoulinHelped.Lineage
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped MoulinHelped.Approvals.Core MoulinHelped.Linking.Core MoulinHelped.Linking.Keep.Core MoulinHelped.ByteMove.Tie
open Common.Hop (leaves_bind leaves_map)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {β γ : Type} {P P' : KeyInfo → Prop} {t : Task G} {i : Party G}

theorem leaves_both {Z α : Type} {V : Z → Type} {A B : α → Prop} {p : Prog Z V α} (h : Leaves A p) (h' : Leaves B p) :
    Leaves (fun a => A a ∧ B a) p := by
  induction p with
  | ret a => exact ⟨h, h'⟩
  | draw q k ih => exact fun b => ih b (h b) (h' b)
  | ask z k ih => exact fun v => ih v (h v) (h' v)
def Names (P : KeyInfo → Prop) : PostCommit G β → Prop
  | .done _ | .fail => True
  | .send _ k => ∀ r l, Names P (k r l)
  | .ask x k => (∀ key sh, x = .store key sh → P key) ∧ ∀ y, Names P (k y)
theorem Names.mono {p : PostCommit G β} (h : Names P p) (u : ∀ key, P key → P' key) : Names P' p := by
  induction p with
  | done a => trivial
  | fail => trivial
  | send m k ih => exact fun r l => ih r l (h r l)
  | ask x k ih => exact ⟨fun key sh e => u key (h.1 key sh e), fun y => ih y (h.2 y)⟩
theorem names_bind {p : PostCommit G γ} {f : γ → PostCommit G β} (h : Names P p) (h' : ∀ a, Names P (f a)) : Names P (p >>= f) := by
  induction p with
  | done a => exact h' a
  | fail => trivial
  | send m k ih => exact fun r l => ih r l (h r l)
  | ask x k ih => exact ⟨h.1, fun y => ih y (h.2 y)⟩
theorem names_map {p : PostCommit G γ} {f : γ → β} (h : Names P p) : Names P (f <$> p) := names_bind h fun _ => trivial
theorem names_flight (m : Outgoing G OutputShares) : Names P (exchange m : PostCommit G _) := fun _ _ => trivial
theorem names_require (p : Prop) : Names P (require p : PostCommit G _) := by unfold require; split_ifs <;> trivial
theorem names_fitted (s f l) : Names P (fitted s f l : PostCommit G _) := by unfold fitted; cases fit G.point s f l <;> trivial
theorem names_listing (s e x step) : Names P (listing i s e x step : PostCommit G _) := names_map (names_flight _)
theorem names_opened (x step) : Names P (openChecked t i x step) :=
  names_bind (names_listing _ _ _ _) fun _ => names_bind (names_fitted _ _ _) fun _ => trivial
theorem names_spread (n x more step) : Names P (openBatched t i n x more step) :=
  names_bind (names_flight _) fun _ => names_bind (names_fitted _ _ _) fun _ => names_bind (names_listing _ _ _ _) fun _ =>
    names_bind (names_fitted _ _ _) fun _ => trivial
theorem names_ask {x : Ask} (h : isStore x = false) : Names P (ask x : PostCommit G _) :=
  ⟨fun _ _ e => (by rw [e] at h; cases h), fun _ => trivial⟩
theorem names_storing {s key share} (h : P key) : Names P (storing s key share : PostCommit G _) :=
  ⟨fun _ _ e => (by cases e; exact h), fun _ _ _ => ⟨nofun, fun _ => trivial⟩⟩
theorem names_tagTest (of n x s more) : Names P (tagTest t i of n x s more) :=
  have l (k y) : Names P (do pure ((← fitted t.testers (t.degree true) (← listing i t.testers t.testers y (.tag k of x s))) 0) : PostCommit G Vals) :=
    names_bind (names_listing _ _ _ _) fun _ => names_bind (names_fitted _ _ _) fun _ => trivial
  names_bind (l _ _) fun _ => names_bind (l _ _) fun _ => names_bind (l _ _) fun _ => names_bind (l _ _) fun _ => names_require _
theorem names_keying {rid no of} : Names (fun y => y.runNo = no ∧ y.keyNo = of ∧ y.committee = t.committee) (keygenFinish t i rid no of) :=
  names_bind (names_flight _) fun _ => names_bind (names_opened _ _) fun _ => names_bind (names_ask rfl) fun _ =>
    names_bind (names_ask rfl) fun _ => names_bind (names_spread _ _ _ _) fun _ => names_bind (names_require _) fun _ =>
      names_bind (names_require _) fun _ => names_bind (names_tagTest _ _ _ _ _) fun _ => names_storing ⟨rfl, rfl, rfl⟩
theorem names_handing {key ρ no} : Names (· = { key with runNo := no, committee := ρ }) (resharing t i key ρ no) :=
  names_bind (names_flight _) fun _ => names_bind (names_require _) fun _ => names_bind (names_tagTest _ _ _ _ _) fun _ => names_storing rfl
theorem names_loading {key word told} : Names P (openMaskedKey t i key word told) :=
  names_bind (names_spread _ _ _ _) fun _ => names_bind (names_ask rfl) fun _ => trivial
theorem names_signing {pool ts m} : Names P (signing t i pool ts m) :=
  names_bind (names_ask rfl) fun _ => names_bind (names_flight _) fun _ => names_bind (names_spread _ _ _ _) fun _ =>
    names_bind (names_ask rfl) fun _ => names_bind (names_require _) fun _ => names_bind (names_opened _ _) fun _ =>
      names_bind (names_opened _ _) fun _ => names_bind (names_require _) fun _ _ _ => trivial

def Sound (w : World G) (s : State G) : Prop := ∀ a ∈ s.runs, ∀ k ∈ a.wait, ∀ r l, Names (Linking.Keep.Numbers w a.transcript) (k r l)
theorem Sound.mono {w w' : World G} {s : State G} (h : Sound w s) (u : w.committed <+: w'.committed) : Sound w' s :=
  fun a m k e r l => (h a m k e r l).mono fun _ v => numbers_mono v u
theorem settle_names (wide : Bool → X Vals) {w : World G} {c : ℕ} {p : PostCommit G (Option ReadyBatch)} {s : State G} {a : OnlineRun G}
    (h : s.runs[c]? = some a) (ok : Sound w s) (g : Names (Linking.Keep.Numbers w a.transcript) p) :
    Leaves (fun r => Sound w r.2 ∧ ∃ l, keys r.2 = l ++ keys s ∧ ∀ x ∈ l, Linking.Keep.Numbers w a.transcript x.2) (State.settle (hooks wide) c p s) := by
  induction p generalizing s with
  | done x =>
    refine ⟨fun b m => ?_, [], rfl, nofun⟩
    change b ∈ s.runs.modify c _ at m
    rw [List.modify_eq_set_getElem?, h] at m
    exact (List.mem_or_eq_of_mem_set m).elim (ok b) fun e => e ▸ ok a (List.mem_of_getElem? h)
  | fail => exact ⟨ok, [], rfl, nofun⟩
  | send m k ih =>
    simp only [State.settle, h, Option.elim, pure_bind, Option.getD_some]
    exact ⟨fun b u => (List.mem_or_eq_of_mem_set u).elim (ok b) fun e => e ▸ fun k' u => (by cases u; exact g), [], rfl, nofun⟩
  | ask x k ih =>
    simp only [State.settle, h, Option.elim]
    refine leaves_bind (p := s.serve a x) (serve_leaves s a x) fun r ⟨e₁, e₂, _, e₃⟩ => ?_
    refine leaves_mono (ih r.1 (e₁ ▸ h) (fun b m => ok b (e₁ ▸ m)) (g.2 r.1)) fun r' ⟨u, l, e, v⟩ => ⟨u, ?_⟩
    rw [e₃] at e
    cases x with
    | store key share =>
      refine ⟨l ++ [(a.party, key)], by simpa using e, fun y m => (List.mem_append.1 m).elim (v y) fun m => ?_⟩
      rw [List.mem_singleton.1 m]; exact g.1 key share rfl
    | _ => exact ⟨l, e, v⟩
theorem new_names (wide : Bool → X Vals) {w : World G} {p : PostCommit G (Option ReadyBatch)} {s : State G} {j d own} (ok : Sound w s)
    (g : Names (Linking.Keep.Numbers w d) p) : Leaves (fun r => Sound w r.2)
      (State.settle (hooks wide) s.runs.length p { s with runs := s.runs ++ [⟨j, d, own, [], none, none⟩] }) :=
  leaves_mono (settle_names wide (a := ⟨j, d, own, [], none, none⟩) (by simp)
    (fun b m => (List.mem_append.1 m).elim (ok b) fun m => List.mem_singleton.1 m ▸ nofun) g) fun _ u => u.1
theorem enter_names (wide : Bool → X Vals) {w : World G} {I} (b : PrepRun G) (κ) (s : State G) (ok : Sound w s) (hI : b.transcript.sid = some I)
    (m : I ∈ w.committed.map (·.1)) : Leaves (fun r => Sound w r.2) (State.enter (hooks wide) (entryOf w I b κ) s) := by
  obtain ⟨j, ⟨t, past⟩, own, log, wait, kept⟩ := b
  unfold State.enter
  cases t with
  | keygen ρ =>
    exact leaves_bind (P := fun r : OutputShares × PostCommit G (Option ReadyBatch) => Names (Linking.Keep.Numbers w ⟨.keygen ρ, past⟩) r.2)
      (leaves_map _ fun _ => names_map (names_keying.mono fun y u => ⟨I, hI, m, u.1, by rw [u.1]; exact ⟨u.2.1, u.2.2⟩⟩))
      fun r u => new_names wide ok u
  | batch S key K =>
    have e : ∃ S' K', (entryOf w I ⟨j, ⟨.batch S key K, past⟩, own, log, wait, kept⟩ κ).transcript.task = .batch S' key K' := by
      show ∃ S' K', (Transcript.afterCommit _).task = _
      rw [Transcript.after_t]; obtain ⟨K, _ | k, w, T⟩ := K <;> exact ⟨_, _, rfl⟩
    obtain ⟨S', K', e⟩ := e
    simp only [e]
    exact new_names wide ok (names_map names_loading)
  | reshare S key ρ =>
    exact new_names wide (d := ⟨.reshare S key ρ, past⟩) ok (names_map (names_handing.mono fun y u => ⟨I, hI, m, by rw [u]; rfl, by rw [u]⟩))
end MoulinHelped.Lineage
