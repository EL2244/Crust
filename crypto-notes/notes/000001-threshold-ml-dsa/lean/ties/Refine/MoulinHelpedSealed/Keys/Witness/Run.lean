import Refine.MoulinHelpedSealed.Keys.WitnessRun
import Refine.MoulinHelpedSealed.Keys.Witness.Stores
import Refine.MoulinHelpedSealed.Witness.Run
import MoulinHelped.Sealed.OnBytes.Keys.Witness.SignsRun
/-! # The run on bytes is a run on the code -/
noncomputable section
namespace Refine.MoulinHelpedSealed.Keys
open Classical Finset Function Common Common.Threshold MoulinHelped Shared.Games Moulin.Proof
open MoulinHelped.Sealed.OnBytes (Bid)
open MoulinHelped.Sealed.OnBytes.Keys MoulinHelped.Sealed.OnBytes.Keys.Making MoulinHelped.Sealed.OnBytes.Keys.Making.Seen
open MoulinHelped.Sessions (types)
open MoulinHelped.ByteMove.Two (Tri Sit tb zeros commonOf privateOf)
open MoulinHelped.ByteMove.Two (trio_on0 trio_ok)
open Refine.Helped (Tables Sound RoundOk)
open MoulinHelped.Sealed.OnBytes.Run (common_le rd_facts bf_eq)
open MoulinHelped.Sealed.OnBytes.Run.Later (Sequel)

theorem move_short (wide : System.Platform.numBits = 64) {key : KeyInfo} {U : Sequel} (hk : key.committee = 0) {n} (hn : n < 25) (j) : MoulinHelpedSealed.Short (moveAt key U n j) := by
  have so : Sound (tb key) := ⟨trio_ok, ByteMove.Two.Script.Kind.ok (.inr ⟨key, hk, rfl⟩), wide⟩
  let link (n m : ℕ) : Link Tri :=
    { party := ⟨0, by decide⟩, task := tb key, parts := [], runBelow := .inl 0, first := 0, keys := 0, n := n, attempts := m, live := 1, fast := true }
  unfold moveAt; split_ifs with c₁ c₂
  · show List.length _ < _; decide +kernel
  · trivial
  have ag : ageAt n < 23 := by unfold ageAt; split_ifs <;> omega
  generalize ageAt n = k at ag
  unfold Sequel.feed; split_ifs with d₁ d₂
  · have f := rd_facts hk k d₁
    have : (Sealed.OnBytes.framed (tb key) ((tb key).rounds.getD k []) (U.B k) j).length < 2 ^ 50 :=
      framed_short (l := link k 0) (Refine.Helped.roundOk_session so rfl (.inl rfl)) _ j ((common_le (.inr ⟨key, hk, rfl⟩) f.2.1).trans_lt f.1)
    show List.length (Sealed.OnBytes.framed (tb key) ((tb key).rounds.getD k []) (U.B k) j ++ _ ++ _) < _
    simp only [List.length_append, zeros, List.length_replicate]; split <;> omega
  · show List.length _ < _; decide +kernel
  · have lt : k - 20 < 3 := by omega
    generalize k - 20 = m at lt
    have f := bf_eq key m (lt.trans (by decide))
    have : (Sealed.OnBytes.framed (tb key) ((fastRounds (tb key) 1 1).getD m []) (U.W m) j).length < 2 ^ 50 :=
      framed_short (l := link m 1) (Refine.Helped.roundOk_short so rfl nofun rfl ⟨by show 1 ≤ 255; omega, by show 1 ≤ 255; omega⟩) _ j
        ((common_le (F := Sealed.OnBytes.Run.bf key m) (.inr ⟨key, hk, rfl⟩) (by rw [f]; simp)).trans_lt (by
          rw [f]; show Form.size (Sealed.OnBytes.Run.formAt m) + 0 < _; interval_cases m <;> decide))
    exact this.trans (by norm_num)
variable (o : (z : Making.Octet Tri) → Making.Octet.Ans Tri z)
abbrev tablesAt : Tables := ⟨fun f => o (.inl (.inr (.inl f))), fun z => o (.inl (.inl z)), kem, 0, fun _ => Classical.arbitrary _, 0, 0⟩
def spareAt : (z : Spare Tri) → Spare.Ans Tri z | .inl x => o (.inl (.inr (.inr x))) | .inr x => o (.inr x)
theorem tab_at : tab (tablesAt o) (spareAt o) = o := funext fun z => by rcases z with (_ | _ | _) | _ <;> rfl
variable {o}
theorem follows_told {At} (wp : WishPart) (hO : ∀ i k, (at' site (tablesAt o) (spareAt o) seed 0 0 i).Opens (At i) k) (hF : ∀ i k, (at' site (tablesAt o) (spareAt o) seed 0 0 i).Feeds (At i) k)
    (l : List (Sit × (Command (types Tri Unit) ⊕ Bid))) (hl : ∀ x ∈ l, MoulinHelpedSealed.Short x.2) :
    ∀ (w : World site Tri) (c : Board), Rel site (tablesAt o) (spareAt o) seed 0 0 At w c → ¬ Doubled (X := tablesAt o) (told o l c) →
      ∃ w', ((), w') ∈ (lawWith (fun x w => .pure (World.move (tablesAt o) x w)) (calling l) w).support ∧ Rel site (tablesAt o) (spareAt o) seed 0 0 At w' (told o l c) := by
  have step (x : Sit × (Command (types Tri Unit) ⊕ Bid)) (s : MoulinHelpedSealed.Short x.2) (c : Board) (b : Base site (tablesAt o) (spareAt o) seed 0 0 c) :
      (Hop.eval o (rule.answer (.step x.1 0 x.2) c)).2 = (next site (tablesAt o) (spareAt o) seed 0 0 (.step x.1 0 x.2) c).2 := by
    have m := Sealed.OnBytes.Run.eval_mem o ((passed site kem (.step x.1 0 x.2)).serve rule.answer c)
    have e := fixed_next b (.step x.1 0 x.2)
    rw [tab_at] at e
    erw [e] at m
    rw [← (PMF.mem_support_pure_iff ..).1 m, passed, if_pos s]
    exact (congrArg Prod.snd (Hop.eval_bind o (rule.answer (.step x.1 0 x.2) c) fun r => .ret (r.1.map (·.1), r.2))).symm
  have keeps (l : List (Sit × (Command (types Tri Unit) ⊕ Bid))) (hl : ∀ x ∈ l, MoulinHelpedSealed.Short x.2) : ∀ c : Board, Base site (tablesAt o) (spareAt o) seed 0 0 c →
      Doubled (X := tablesAt o) c → Doubled (X := tablesAt o) (told o l c) := by
    induction l with
    | nil => exact fun _ _ t => t
    | cons x l ih =>
      intro c b t
      rw [told_cons, step x (hl x (.head _)) c b]
      exact ih (fun y m => hl y (.tail _ m)) _ (next_base wp b _).1 ((next_base wp b _).2 t)
  induction l with
  | nil => exact fun w c h _ => ⟨w, (PMF.mem_support_pure_iff ..).2 rfl, h⟩
  | cons x l ih =>
    intro w c h n
    obtain ⟨-, h'⟩ := moved wp hO hF (.step x.1 0 x.2) h fun t => n (keeps _ hl c h.base t)
    rw [told_cons, step x (hl x (.head _)) c h.base] at n ⊢
    obtain ⟨w', u, v⟩ := ih (fun y m => hl y (.tail _ m)) _ _ h' n
    exact ⟨w', (PMF.mem_support_bind_iff ..).2 ⟨_, (PMF.mem_support_pure_iff ..).2 rfl, u⟩, v⟩
theorem calling_calls {G : Setup} (o : Call G → Bool) (l : List (Party G × (Command (types G Unit) ⊕ Bid))) : ∀ n, l.length ≤ n → Law.Calls o (calling l) n := by
  induction l with
  | nil => exact fun _ _ => trivial
  | cons x l ih =>
    intro n h
    have b := Bool.toNat_le (o (.step x.1 0 x.2))
    rw [List.length_cons] at h
    exact ⟨by omega, fun _ => ih _ (by omega)⟩
theorem calling_none {G : Setup} (l : List (Party G × (Command (types G Unit) ⊕ Bid))) : Law.Calls Call.isOra (calling l) 0 := by
  induction l with
  | nil => trivial
  | cons x l ih => exact ⟨le_rfl, fun _ => ih⟩
theorem signs_of (wp : WishPart) (us : UsingPart) (mk : MakingPart) : SignsOnCode := fun wide => by
  obtain ⟨S, ok⟩ := plot
  obtain ⟨U, ok'⟩ := Sealed.OnBytes.Run.Later.sequel S.key S.v ok.home fun _ => rfl
  obtain ⟨f, e, tb⟩ := tablePart S.g S.T U.T S.key
  obtain ⟨l, ln, s', h⟩ := runs_len ok ok' (o := tableAt S.g f e) fun m => let ⟨γ, a, v, q, _, st⟩ := tb m; ⟨γ, a, v, q, st⟩
  let o : (z : Making.Octet Tri) → Making.Octet.Ans Tri z := tableAt S.g f e 0
  have s (x) (m : x ∈ l) : MoulinHelpedSealed.Short x.2 := (s' x m).elim (fun ⟨n, u, v⟩ => v ▸ bid_short S n x.1 u) fun ⟨n, u, v⟩ => v ▸ move_short wide ok.home u x.1
  replace h := h 0
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇⟩ := h.ends ok' ok.home
  have valid (m) : fixed S.g (do KeyOnly.accepts hash 55 (S.key.pk (← call (Box.Ora.a S.key.rho))) m (Sealed.OnBytes.Run.Later.signature S.key)) = .pure True :=
    ok.table ▸ Sealed.OnBytes.Run.Later.valid S.key m
  have len (x : Dig) : (kem.gen x).1.length = 1568 := (List.length_append ..).trans (by rw [List.length_ofFn, List.length_replicate])
  have hT : Suits site Tri (tablesAt o).K := ⟨tri_laid, List.length_replicate, ⟨len, fun _ _ _ => (List.length_append ..).trans (by rw [List.length_ofFn, List.length_replicate]),
    fun _ => Iff.rfl⟩, len, wide⟩
  choose At _ hO hF using fun i => mk Tri (at' site (tablesAt o) (spareAt o) seed 0 0 i) hT
  have hU (i) := us Tri (at' site (tablesAt o) (spareAt o) seed 0 0 i) hT (At i)
  obtain ⟨w, mw, rel⟩ := follows_told (At := At) wp (fun i k => by cases k; exacts [(hU i).1, hO i]) (fun i k => by cases k; exacts [(hU i).2, hF i]) l s
    ⟨⟨([], ()), []⟩, seed, 0, fun _ => {}, false⟩ start ⟨⟨rfl, fun _ => rfl, fun _ => ⟨rfl, rfl⟩, nofun⟩, rfl, rfl, rfl, rfl, fun i => ⟨rfl, .nil, rfl, fun _ => .none⟩⟩ e₄
  have lg : w.log = viewed (told (tableAt S.g f e 0) l start) := rel.log
  refine ⟨Tri, site, tablesAt o, l, S.key, [], one, Sealed.OnBytes.Run.Later.signature S.key, seed, 0, hT, tri_fits, fun _ => calling_none l,
    ⟨fun _ => calling_calls _ l _ ln, fun _ => calling_calls _ l _ ln⟩, trio_on0, rfl, rfl, rfl, ((), w), mw, rel.sound, lg ▸ e₁, lg ▸ e₂, lg ▸ e₃,
    fun i => ?_, lg ▸ e₅, ?_, valid _, [0], ?_⟩
  · obtain ⟨r, e⟩ := (h.desk i).named
    have m := (rel.desks i).shares
    erw [e] at m
    obtain ⟨x, l', u, -, v⟩ := List.forall₂_cons_right_iff.1 m
    exact ⟨x, v ▸ List.mem_cons_self, u.key.symm⟩
  · show Yields S.g w.log _ _ _ _ _
    rw [lg]; exact (congrArg (Yields · _ _ _ _ _ _) ok.table).mpr e₇
  · show fixed _ ((Prog.via _ _ : Prog _ _ Prop) >>= _) = _
    rw [Hop.fixed_bind, fixed_through _ S.g _ fun _ => rfl]
    erw [valid [0]]
    rw [PMF.pure_bind]
    refine congrArg PMF.pure (eq_true ⟨trivial, ?_⟩)
    show Stored w.log S.key ∧ ¬ Excused w.log S.key [0] ∧ Budget w.log ∧ Capped w.log
    rw [lg]
    exact ⟨e₃, e₆, e₁, e₂⟩
/-- The goal on secrets is won at each world within budget and caps where an honest machine keeps a share. -/
theorem wins_secret {G : Setup} {T : Site} (X : Tables) (w : World T G) (hb : Budget w.log) (hc : Capped w.log) (i) (hi : ¬ w.log.Corrupt i) (x) (hx : x ∈ (w.bench i).shares) :
    fixed (table X) (RealKem.exposed T.wire (.modQ i x.1 fun c => (pointsOf x.2 c).2) w.read) = .pure True :=
  congrArg PMF.pure (eq_true ⟨⟨hi, (x.1, pointsOf x.2, fun _ => none), List.mem_map.2 ⟨_, List.mem_map.2 ⟨x, hx, rfl⟩, rfl⟩, rfl, fun _ => rfl⟩, hb, hc⟩)
theorem secret_of_run (h : SignsOnCode) : SecretWon := fun wide => by
  obtain ⟨G, T, X, l, key, msg, rid, σ, seed, hedge, s, f, -, p, -, -, -, nc, e, m, b, bu, ca, -, sh, -, y, -⟩ := h wide
  obtain ⟨⟨j, hj⟩, _, _, _, hy, -⟩ := y
  obtain ⟨⟨run, x, z, n, ev, mk, -⟩, -⟩ := hy j hj
  obtain ⟨g, -, hg, -⟩ := bu _ _ ⟨j, run, x, z, _, n, ev, mk⟩
  obtain ⟨v, hv, -⟩ := sh g
  exact ⟨G, T, X, l, seed, hedge, s, f, p, nc, e, m, b, _, _, _, wins_secret X e.2 bu ca g hg v hv⟩
end Refine.MoulinHelpedSealed.Keys
