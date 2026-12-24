// The signer without a wallet. Input: mode, 0, then seed, message, noise, image digest (32 bytes each) and the account.
// Mode 0 exports the leaf word after the key's self-test. Mode 1 makes the leaf word, as before the screen, and then
// signs. Mode 2 runs the known-answer test between the two. Marks: 0 start, 1 leaf word made, 2 test done, 98 reply
// sent. Counts: result, bytes sent.
#include "signer.h"
#include "account.h"
static u32 cell[4][8];
void _start(void) {
    const u32 *h = (const u32 *)HOST;
    u32 r = 0, lw[8];
    struct sign_in in = {cell[0], cell[1], cell[2], cell[3]};
    copy(cell, h + 2, 128);
    copy(&signer_account, h + 34, 100);
    signer_account.test = !h[0];
    MARK(0);
    signer_key(cell[0], (u8 *)lw);
    MARK(1);
    if (!h[0])
        port_send(lw, 32);
    else {
        if (h[0] == 2) r = signer_kat();
        MARK(2);
        if (!r) r = signer_sign(&in);
    }
    MARK(98);
    wipe(cell, 128);
    wipe(signer_work, signer_work_len);
    COUNT(r);
    COUNT(port_sent());
    MARK(99);
}
