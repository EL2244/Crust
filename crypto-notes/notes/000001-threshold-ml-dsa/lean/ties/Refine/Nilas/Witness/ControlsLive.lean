import Refine.Nilas.Witness.ContextLives
import Refine.Nilas.Witness.LeakProof
/-!
# The controls with named seeds and with leaks have content

The adversary of `HiddenIsNeeded` wins at least with the chance `ready`. For a fixed pair of keys, it and the adversary of `Leaky.LeaksMustCount`
get both vouches as often as Sign returns under both keys. For FIPS 204, `ready` depends on the table of `H`: it is positive on one chosen table,
under a chosen `G`, and 0 on another. It is also positive for a signer that gives up on some coins.
-/
noncomputable section
namespace Refine.Nilas.Seeded
open Aeneas Aeneas.Std Common Rust nilas Classical
open Refine.Nilas.Code

/-- All calls returned, nobody is corrupted, nothing is approved, and the verifier passes the forgery, which wins. -/
def Lost {Y : Setting} (X : nilas.Ext) (o : Output) (s : Code.State) : Prop :=
  s.broke = false ∧ s.corrupt = [] ∧ s.log = [] ∧ (∃ v, @verdict X o = some (some v)) ∧ @wins Y X o s
/-- The chance `ready` is positive, and for some pair of identities that the crate makes both adversaries win on some path, on all streams and
lasting secrets. -/
def Falls {Y : Setting} (C : Outside Y) (g : Y.Table) : Prop := ready C g ≠ 0 ∧ ∃ a s₀ s₁ i₀ i₁, let O := C.O g a
  Paired C g a s₀ s₁ i₀ i₁ ∧
  (∀ u, let x₀ : Party := ⟨s₀, u (.inr 0), some i₀⟩; let x₁ : Party := ⟨s₁, u (.inr 1), some i₁⟩
    ∃ r ∈ (Common.fixed g ((thief Y (u (.inr 0)) (u (.inr 1)) (a, [x₀.key, x₁.key])).serve (host true C.X O u)
      ⟨⟨[x₀, x₁], [], fun _ => none, 0, [], false, []⟩, []⟩)).support, Lost (Y := Y) (C.X O) r.1 r.2.code) ∧
  ∀ l₀ l₁, let x₀ : Party := ⟨s₀, l₀, some i₀⟩; let x₁ : Party := ⟨s₁, l₁, some i₁⟩
    ∃ r ∈ (Common.fixed g ((Leaky.burglar Y (a, [x₀.key, x₁.key])).serve (Leaky.host C.X O)
      (⟨[x₀, x₁], [], fun _ => none, 0, [], false, []⟩, []))).support, Lost (Y := Y) (C.X O) r.1 r.2.1
/-- Keys that bind nothing and hold their seeds, with a Sign that gives up unless the first byte of its coins is 0. -/
def tires (rnd : Coins) : Option Bytes := if rnd 0 = 0 then some (.replicate 4627 0) else none
def tired : Keys := { laxApart with sign := fun _ _ rnd => pure (tires rnd) }
/-- **Such wins exist**, for identities of ML-DSA-65 or ML-DSA-87 on calls that are FIPS 204, under a chosen `G` and a chosen table of `H` that
answers all messages alike, whatever the other hashes answer. They also exist at each table, on calls that obey the game's laws, for keys
that bind nothing and a Sign that gives up on some coins for each message. In both cases signatures bind no message. **No bound holds at all tables**: for all calls that are FIPS 204 the chance is 0 at a table whose `H` is
constant, where all seeds give one key or none. -/
def ControlsLive : Prop :=
  (∀ row s, s ≠ .MlDsa44 → (⟨2, row, lax, s⟩ : Setting).Ok → ∃ (K : Keys) (G : Stream) (Λ : Layout) (S : Stock ⟨2, row, K, s⟩ G Λ),
    K.Standard G Λ (Mldsa.par s) ∧ Streams S.toOutside ∧ ∃ h : Bytes → Out, ∀ g, (∀ x, g (.h x) = h x) → Falls S.toOutside g) ∧
  (∀ row, let Y : Setting := ⟨2, row, tired, .MlDsa87⟩
    Y.Ok → ∃ C : Calls Y, Streams C.toOutside ∧ ∀ g, (∀ a sk m, ∃ rnd, (C.O g a).sign Y.set sk m rnd = none) ∧ Falls C.toOutside g) ∧
  ∀ (Y : Setting) G Λ (S : Stock Y G Λ), ∃ g, ready S.toOutside g = 0

open Aeneas.Std.WP Fips204 ShortLived.Witness
set_option maxRecDepth 10000
theorem falls_of {Y : Setting} {C : Outside Y} {g a s₀ s₁ i₀ i₁} (hT : Y.T = 2) (ok : Y.Ok) (hi : Y.ids ≠ .MlDsa44) (hS : Streams C)
    (h : Paired C g a s₀ s₁ i₀ i₁) (zero : Given C g a i₀ i₁ 0 0) : Falls C g := by
  have any {α : Type} [Fintype α] [Nonempty α] (c : α) : c ∈ (unif α).support := PMF.mem_support_uniformOfFintype c
  have sure : True ∈ (vouching C g a i₀ i₁).support :=
    (PMF.mem_support_bind_iff ..).2 ⟨0, any 0, (PMF.mem_support_map_iff ..).2 ⟨0, any 0, eq_true zero⟩⟩
  refine ⟨(PMF.mem_support_iff ..).1 ?_, a, s₀, s₁, i₀, i₁, h, fun u => ?_, fun l₀ l₁ => ?_⟩
  · exact (PMF.mem_support_bind_iff ..).2 ⟨a, any a, (PMF.mem_support_bind_iff ..).2 ⟨s₀, any s₀, (PMF.mem_support_bind_iff ..).2
      ⟨s₁, any s₁, (PMF.mem_support_bind_iff ..).2 ⟨0, any 0, (PMF.mem_support_map_iff ..).2 ⟨0, any 0, eq_true ⟨i₀, i₁, h, zero⟩⟩⟩⟩⟩⟩
  · obtain ⟨paths, law⟩ := (hiddenIsNeeded Y C hT ok hi hS).2.1 g u a s₀ s₁ i₀ i₁ h
    obtain ⟨r, hr, two⟩ := (PMF.mem_support_map_iff ..).1 (law.symm ▸ sure)
    obtain ⟨b₁, b₂, b₃, -, won⟩ := paths r hr
    exact ⟨r, hr, b₁, b₂, b₃, won (of_eq_true two)⟩
  · obtain ⟨paths, law⟩ := (Leaky.leaksMustCount Y C hT ok hi).2 g a s₀ s₁ l₀ l₁ i₀ i₁ h
    obtain ⟨r, hr, two⟩ := (PMF.mem_support_map_iff ..).1 (law.symm ▸ sure)
    obtain ⟨b₁, b₂, b₃, -, won⟩ := paths r hr
    exact ⟨r, hr, b₁, b₂, b₃, won (of_eq_true two)⟩
theorem keyGen_same {p X b} {x y : Bytes} (h : ∀ x y, X.H x = X.H y) : keyGen p X b x = keyGen p X b y := by
  have e : X.h (x ++ integerToBytes p.k 1 ++ integerToBytes p.l 1) 128 = X.h (y ++ integerToBytes p.k 1 ++ integerToBytes p.l 1) 128 := by
    rw [Xof.h, Xof.h, h]
  rw [keyGen, keyGen, keyGenInternal, keyGenInternal, e]
theorem tires_len {rnd σ} (h : σ ∈ tires rnd) : σ.length = 4627 := by
  cases (Option.ite_none_right_eq_some.1 h).2; exact List.length_replicate
def tiredAnswers (row) (g : (laxly 2 row).Table) (a : Rho × Mat) : Code.Answers :=
  { laxAnswers 2 row g a with keygen := fun _ s => some (seedKey s, []), sign := fun _ _ _ => tires }
theorem tired_short (row g a) : Refine.Nilas.Short (oraclesWith ⟨2, row, tired, .MlDsa87⟩ g a (tiredAnswers row g a)) := by
  have := Witness.max_ge
  refine ⟨fun _ _ k h => ?_, fun _ _ _ _ σ h => (tires_len h).trans_le (by omega)⟩
  obtain rfl := Option.some.inj h; simp only [seedKey_length, List.length_nil]; omega
def tiredCalls (row : ShortLived.Row) : Calls ⟨2, row, tired, .MlDsa87⟩ where
  toOutside := outsideWith _ (tiredAnswers row) (fun _ _ _ _ => rfl) (fun _ _ => rfl) (tired_short row)
  mat a _ := a.2
  own _ := rfl
  keys _ s := ⟨fix 32 (seedKey s), _, rfl, fun _ _ => ⟨rfl, fun x hx => by
    obtain rfl := Option.some.inj hx; exact ⟨rfl, fun _ _ => rfl⟩⟩⟩
  vouch _ _ _ _ _ _ _ := rfl
  stock _ _ _ _ _ _ _ v := of_decide_eq_true v (.inr rfl)
  wider _ _ _ _ _ v := decide_eq_true fun _ => of_decide_eq_true v (.inl rfl)

theorem controlsLive : ControlsLive := by
  refine ⟨fun row s hi ok => ?_, fun row ok => ?_, fun Y G Λ S => ⟨calm Y fun _ => 0, ?_⟩⟩
  · obtain ⟨⟨Λ, -⟩, all⟩ := stockLive
    obtain ⟨K, hK, -⟩ := all Λ 2 row s fun _ => triples (.replicate 256 8192)
    obtain ⟨S, hS⟩ := streamsLive ⟨2, row, K, s⟩ (fun _ => triples (.replicate 256 8192)) Λ
    obtain ⟨T, all⟩ := Public.stock_pair row s hi (Public.even_expands hi) S
    refine ⟨K, _, Λ, S, hK, hS, T, fun g hg => ?_⟩
    obtain ⟨a, i₀, i₁, h, zero⟩ := all g hg
    exact falls_of rfl ok hi hS h ⟨zero _ (.head _) _, zero _ (.tail _ (.head _)) _⟩
  · let C := tiredCalls row
    have hS : Streams C.toOutside := fun g a _ => Witness.calls_run _ (tired_short row g a)
    have no : tires 1 = none := rfl
    have yes : (tires 0).isSome := rfl
    refine ⟨C, hS, fun g => ⟨fun _ _ _ => ⟨1, no⟩, ?_⟩⟩
    have made (s : Coins) : ∃ i, @enrol (C.X (C.O g 0)) .MlDsa87 (s, 0) = some ⟨s, 0, some i⟩ ∧ bytes i.public.val = seedKey s ∧
        Serves ⟨2, row, tired, .MlDsa87⟩ (C.O g 0) i := by
      obtain ⟨r, er, hr, hs⟩ := spec_imp_exists (from_seed_spec (C.runs g 0).1 .MlDsa87 (arr 32#usize s))
      obtain ⟨i, rfl, hi⟩ := Option.map_eq_some_iff.1 hr
      have k := (congrArg Prod.fst hi).trans (congrArg seedKey (fixed_arr 32#usize _))
      refine ⟨i, congrArg (Option.map _) (value_ok er), k, (congrArg _ k).trans (seedKey_length _), fun m _ σ h => ?_⟩
      rw [hs i rfl]
      exact ⟨tires_len h, (lax_verify 2 row g 0 87 (bytes i.public.val) m σ).2 fun c => absurd c (by decide)⟩
    obtain ⟨i₀, e₀, k₀, v₀⟩ := made 0
    obtain ⟨i₁, e₁, k₁, v₁⟩ := made 1
    refine falls_of rfl ok nofun hS ⟨e₀, e₁, v₀, v₁, fun c => ?_, ?_⟩ ⟨yes, yes⟩
    · have := List.ofFn_injective (List.append_cancel_right (List.append_cancel_left (k₀.symm.trans (c.trans k₁))))
      exact absurd (congrFun this 0) (by decide)
    · obtain ⟨s1, s2, s3⟩ := forged_sig (Y := ⟨2, row, tired, .MlDsa87⟩) (g := g) (a := 0)
      refine (lax_verify 2 row g 0 ..).2 fun _ => ⟨s1, s2, ?_⟩
      rw [keyOf_zero, s3]
      exact accepts_zero (g := g) (hash := Nilas.hashH) (fun _ => rfl) 0 _
  · rw [ready_eq]
    refine (mean_congr _ fun a _ => (mean_congr _ fun s₀ _ => (mean_congr _ fun s₁ _ => (mean_congr _ fun _ _ => (mean_congr _ fun _ _ =>
      if_neg fun ⟨i₀, i₁, h, _⟩ => h.2.2.2.2.1 ?_).trans (mean_const _ 0)).trans (mean_const _ 0)).trans (mean_const _ 0)).trans
        (mean_const _ 0)).trans (mean_const _ 0)
    have st := (S.standard (calm Y fun _ => 0) a).keygen Y.ids
    have k₀ := (id_set (c := (s₀, 0)) h.1).2
    have k₁ := (id_set (c := (s₁, 0)) h.2.1).2
    rw [st, keyGen_same (y := List.ofFn s₁) fun _ _ => rfl] at k₀
    rw [st, k₀] at k₁
    exact (Prod.mk.inj (Option.some.inj k₁)).1
end Refine.Nilas.Seeded
