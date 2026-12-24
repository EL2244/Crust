import Sylvanite.Proof.Defs.Tokens.IndTop
import Sylvanite.Proof.Impl.Tokens.UnlinkTie
import Sylvanite.Proof.Impl.Tokens.Machine
import Sylvanite.Proof.Math.Tokens.Shade
/-! One step of machine.rs and of the model without secrets. -/
open Aeneas Aeneas.Std sylvanite_tokens
namespace Sylvanite.Tok.Ind
open Client Impl.Tok.Cl Hide Shade

abbrev BPos := At L Bytes Bytes
abbrev BNext := Next L Bytes Bytes Bytes
noncomputable def erP (p : BPos) : Pos := p.map (fun _ => ()) fun _ => ()
noncomputable def erA (a : Act) : Action Unit Unit Stock := a.map (fun _ => ()) (fun _ => ()) blanks
noncomputable def erE (e : Hide.Ev) : Ev := e.map (fun _ => ()) (fun _ => ()) blanks
noncomputable def erN (y : BNext) : Next L Unit Unit Stock := y.map (fun _ => ()) (fun _ => ()) blanks

/-- What holds of an object whose wallet is `cur`. -/
def Sane (c : Config L) (cur : Bytes) (p : BPos) (a : Act) : Prop := Shade.NR Eq c cur cur p a p a
def Stocked (cur : Bytes) : Prop := Shade.WR Eq cur cur
/-- The event has the form that the action asks for. -/
def Due (c : Config L) (cur : Bytes) (a : Act) (e : Hide.Ev) : Prop := Shade.ER Eq c cur cur a e e

variable {c : Config L} {m : Memory} {cur : Bytes} {p : BPos} {a : Act} {e : Hide.Ev}

theorem er_start (op f o now) : start c m op f o now = erN (start c m op f o now) := (map_start ..).symm
theorem er_step : step c m (erP p) (erE e) = erN (step c m p e) := (map_step ..).symm

theorem sane_start (hc : ConfigOk c) (op f o now) :
    Sane c cur (start c m op f o now : BNext).2.1 (start c m op f o now : BNext).2.2 :=
  (Shade.xr_start_eq (m := m) hc).2
theorem sane_step (hc : ConfigOk c) (h : Sane c cur p a) (d : Due c cur a e) :
    Sane c cur (step c m p e).2.1 (step c m p e).2.2 := (Shade.xr_step (m := m) hc bij_eq h d).2
theorem stocked_nil : Stocked [] := ⟨⟨0, []⟩, ⟨0, []⟩, rfl, rfl, rfl, .nil, .rfl⟩

theorem Stocked.dec (h : Stocked cur) : ∃ w, decWallet cur = some w ∧ blanks cur = w.map (fun _ => ()) (fun _ => ()) ∧
    cur.length ≤ 2 ^ 19 := let ⟨w, _, d, _⟩ := h; ⟨w, d, by simp [blanks, d], dec_len d⟩

/-- The event of a read of the wallet. -/
theorem Stocked.read (h : Stocked cur) : Due c cur .readW (.wallet cur (decWallet cur)) ∧
    erE (.wallet cur (decWallet cur)) = .wallet (blanks cur) (some (blanks cur)) := by
  obtain ⟨w, d, b, -⟩ := h.dec
  exact ⟨Shade.ER.wallet h, by simp [erE, Event.map, d, b]⟩

theorem Sane.swap {old new} (h : Sane c cur p (.swapW old new)) : Shade.SwapR Eq cur cur old new old new := by
  cases h <;> first | assumption | (exfalso; simp_all [Pub.Ext, Action.ends])

/-- A swap hits iff the erased wallets are equal; the new wallet is read back; other objects stay sane. -/
theorem Sane.hit {old new} (h : Sane c cur p (.swapW old new)) : (cur = old ↔ blanks old = blanks cur) ∧
    blanks new.bytes = new.map (fun _ => ()) (fun _ => ()) ∧ Stocked new.bytes ∧
    (cur = old → new.bytes ≠ cur ∨ new.version = Client.top ∧ new.held = []) ∧
    (cur = old → ∀ c' p' a', Sane c' cur p' a' → Sane c' new.bytes p' a') := by
  have q := h.swap
  obtain ⟨v, w, ev, ew, -⟩ := q.old1
  obtain ⟨u, eu, ok, su⟩ := q.succ1
  refine ⟨⟨by rintro rfl; rfl, fun x => (q.old1.hit ev ew).2 ?_⟩, by simp [blanks, dec_bytes ok], q.new, ?_,
    fun x _ _ _ y => y.next (x ▸ q.succ1) (x ▸ q.succ1)⟩
  · simp only [blanks, ev, ew, Option.elim, Wallet.map, Wallet.mk.injEq] at x
    exact ⟨x.1, by simpa using congrArg (· = []) x.2⟩
  · rintro rfl
    refine su.imp_left fun s x => ?_
    have := dec_bytes ok
    rw [x, eu] at this; cases this; omega

/-- The Rust action, as the adversary sees it. -/
theorem rust_view {r : machine.Action} (h : actionV r = a.bytes) : rust (erA a) = redact r := by
  have : Pub.seeB ((erA a).map (fun _ => []) (fun _ => []) fun _ => []) = actionV (redact r) := by
    rw [← Impl.Tok.Un.redact_view, h]
    cases a <;> simp [erA, Pub.seeB, Action.map, Action.bytes, Pub.redact]
  rw [rust, this, Function.partialInv_left Impl.Tok.Un.actionV_inj]; rfl

theorem swap_view {r : machine.Action} (h : actionV r = a.bytes) (s : Sane c cur p a) : swapOf r = writes (erA a) := by
  cases r <;> cases a <;> first | rfl | cases h | skip
  · rename_i r _ _
    have : r.val ≠ 2 := by
      cases s <;> first | assumption | (exfalso; simp_all [Action.ends])
    exact if_neg (mt (Impl.Tok.Un.two r).2 this)
  · simp only [actionV, Action.bytes, BAction.swap.injEq] at h
    simp only [swapOf, (Impl.Tok.Un.two _).1 h.1, if_true, ← vV_eq, h.2.1, h.2.2]; rw [s.hit.2.1]; rfl

/-- Without the requests, all but the action is the same. -/
theorem hollow_step (q : Pos) (x : Ev) : (step c m (hollow q) x).1 = (step c m q x).1 ∧
    hollow (step c m (hollow q) x).2.1 = hollow (step c m q x).2.1 ∧
    writes (step c m (hollow q) x).2.2 = writes (step c m q x).2.2 := by
  cases q <;> try exact ⟨rfl, rfl, rfl⟩
  case keySeal => simp only [hollow, step, orStop]; split <;> exact ⟨rfl, rfl, rfl⟩
  simp only [hollow, step, orStop]
  split
  · exact ⟨rfl, rfl, rfl⟩
  · simp only [blinded, List.length_append, List.length_map]
    split
    · exact ⟨rfl, by simp [Function.comp_def], rfl⟩
    · exact ⟨rfl, rfl, rfl⟩

theorem keep_chosen (σ : Notes) (y s a e) : (σ.keep y s a e).chosen = σ.chosen := by unfold Notes.keep; split <;> rfl

theorem keep_plain (σ : Notes) (y a e) : σ.keep y false a e = σ := by unfold Notes.keep; split <;> rfl

def Veiled : BPos → Prop
  | .keyOld .. | .keyNew .. | .keySeal .. | .blind .. | .finalize .. => True
  | _ => False

theorem veiled_step (h : Veiled p) : let y := step c m p e
    (∀ x, y.2.2 = .fail x → y = step c m p (.failed x)) ∧
    (∀ u l, y.2.2 = .get u l → y = step c m p (.failed .malformed)) := by
  cases p <;> try exact h.elim
  all_goals
    simp only [step, orStop, haveKey, keyGet, blinded, stop, Event.toBytes, Event.err]
    constructor <;> intros <;> rename_i q <;> repeat' split at q
    all_goals first | cases q | skip
    all_goals simp_all

end Sylvanite.Tok.Ind
