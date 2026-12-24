/* A signer (the first two objects) and the firmware around it. STACK is the size of the stack, which the signer tests and wipes. */
ENTRY(_start)
SECTIONS {
 . = 0x08000000;
 .text : { *.0.o(.text* .rodata*) *.1.o(.text* .rodata*) . = ALIGN(64); _se = .; *(.text*) *(.rodata*) . = ALIGN(64); etx = .; KEEP(*(.dig)) }
 . = 0x20000000;
 .data : { *(.data*) }
 .bss : { *(.bss*) *(COMMON) }
 _slo = 0x20040000 - STACK;
 /DISCARD/ : { *(.ARM.exidx*) }
}
