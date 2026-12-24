import MoulinHelped.Witness.Bytes.RunKeyLateRounds
import MoulinHelped.Witness.Bytes.RunPre
import MoulinHelped.Witness.OnBytes.RunBytesAll
open Common.Hop Moulin.Proof.Box MoulinMajority MoulinHelped.Approvals
noncomputable section
namespace MoulinHelped.OnBytes.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped
open MoulinHelped.ByteMove.Run MoulinHelped.ByteMove.Run.OnBytes
open MoulinHelped.Approvals (hashOf)

variable {tab : ByteMove.Wit.Tab kit} {g₀ : (z : Ora) → z.Ans} {h : Bytes → Dig} {L : ByteMove.Run.Low ByteMove.Run.Below g₀ h}

theorem wb_tab_ora (u : Sound tab L) (m : ByteMove.Run.Below) (q : Ora) : tab (.inl (.inr (.inr q))) = g₀ q := by
  have s := u _ _ _ _ (L.ora q m)
  have e : fixed tab (raise (ByteMove.Wit.handler kit (.ora q) m)) = PMF.pure (tab (.inl (.inr (.inr q))), m) := rfl
  rw [e] at s
  exact (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).1 s)).1.symm

theorem wk_traces (pk : Sit → Bytes) (H : Dig) : (wkHeld pk H (yOf h pk)).traces = List.ofFn fun j => klTrace0 h pk j := rfl
theorem wk_open (W : Walks) {T : Table ByteMove.Run.Tri} {B : ℕ → Sit → Message ByteMove.Run.Tri} {rid : Dig} {wd : Sit → Vals} {key : KeyInfo}
    {v : Sit → Vals} (kr : KeyRun g₀ T B rid wd key v) (hr : ∀ parts, hashOf h "rid" parts = List.ofFn rid) (u : Sound tab L)
    (s1 : ∀ (l : Link ByteMove.Run.Tri) r p m e y z, l.runBelow = .inl e → (l.task = .keygen 0 ∨ ∃ key, key.committee = 0 ∧ l.task = .batch univ key 4) →
      (l.n = 2 → l.seeds = []) → l.sid.length = 64 →
      (y, z) ∈ (fixed g₀ ((StepCall.reply e r { p with named := (if l.n = 1 then namedOf T l.party else fun _ => none) } 0
        (if l.n = 23 ∧ l.task matches .keygen _ then wd l.party else 0)).answer (L.core m))).support →
      ∃ m', L.act (.step l r p) m y m' ∧ L.core m' = z ∧ L.Keeps 0 m m')
    (s2 : ∀ (l : Link ByteMove.Run.Tri) r p m e y z, l.runBelow = .inr e → l.fast = false → (y, z) ∈ (fixed g₀ ((StepCall.next e r p).answer (L.core m))).support →
      ∃ m', L.act (.step l r p) m y m' ∧ L.core m' = z ∧ L.Keeps 0 m m')
    {pk : Sit → Bytes} {m : ByteMove.Run.Below}
    (hf : (pk, (({ pk := pk } : Wires ByteMove.Run.Tri), m.1), m.2) ∈ (fixed tab (raise ((ByteMove.Wit.Γ kit).first ()))).support)
    (ky : ByteMove.Run.Keys pk) (c : L.core m = .init) (rm : 6 ≤ L.room m) (pz : PrZero kit tab) (k₀ : KInv ({ pk := pk } : Wires ByteMove.Run.Tri) m)
    {Lv : ℕ} (g : (z : (whole kit Lv).Z) → (whole kit Lv).V z)
    (hg : ∀ w, (g (.inr w) : (game kit Lv).V w) = tab w) :
    ∃ κ A q p ν, ∃ (ct : Sit → Sit → Bytes) (l₀ l₇ : Seen (flagOr kit Lv).V) (w₃ : Wires ByteMove.Run.Tri) (m₃ : ByteMove.Run.Below),
      (pk, ((({ pk := pk } : Hosts ByteMove.Run.Tri), ((({ pk := pk } : Wires ByteMove.Run.Tri), m.1), m.2)), l₀)) ∈
        (fixed g (raise ((whole kit Lv).first ()))).support ∧ Tabled g [] l₀ ∧ Tabled g l₀ l₇ ∧
      KlStart Lv g tab h pk ⟨g₀, T, B, rid, wd, key, v, κ, A, q, p, ν⟩ L ct (wkHeld pk (wbHash kit g (rosterOf pk)) (yOf h pk)) w₃ m₃ ∧
      (L.core m₃).2 = GameState.init.2 ∧ w₃.stored = [] ∧ KInv w₃ m₃ ∧
      ∀ (rule refuse : Bool) {β : Type} (cont : Prog (Play ByteMove.Run.Tri) Play.Reply Aim) (hb : CoordinatorProg ByteMove.Run.Tri (β × List ℕ))
        (a : Aim × Option β × Bool) (σ : (whole kit Lv).σ),
        Goes (whole kit Lv) g ((wkHeld pk (wbHash kit g (rosterOf pk)) (yOf h pk), ((w₃, m₃.1), m₃.2)), l₇)
          (meetC kit rule refuse cont hb { parties := [wkS 0, wkS 1, wkS 2] }) a σ →
        Goes (whole kit Lv) g ((({ pk := pk } : Hosts ByteMove.Run.Tri), ((({ pk := pk } : Wires ByteMove.Run.Tri), m.1), m.2)), l₀)
          (meetC kit rule refuse (wkPre (yOf h pk) pk >>= fun _ => cont) hb {}) a σ := by
  obtain ⟨l₀, l₇, w₃, m₃, h0, t0, t7, b, kv, run⟩ := wk_begin W u pz ky hf c rm k₀ g hg
  obtain ⟨κ, A, q, p, ν, ct, ok, nu, r⟩ := first_round kr b
  refine ⟨κ, A, q, p, ν, ct, l₀, l₇, w₃, m₃, h0, t0, t7, ⟨hg, fun x => (hg _).trans (wb_tab_hash u m x),
    fun q => (hg _).trans (wb_tab_ora u m q), u, ok, ⟨s1, s2⟩, hr, nu, r, wk_traces pk _, rfl⟩, b.2.2.2.2.2.1, b.2.2.1, kv, run⟩
end MoulinHelped.OnBytes.Witness
